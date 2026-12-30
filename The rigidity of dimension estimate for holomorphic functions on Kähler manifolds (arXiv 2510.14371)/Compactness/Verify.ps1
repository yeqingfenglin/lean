# Run from PowerShell 7. The pinned Lean toolchain must be installed.
[CmdletBinding()]
param([switch] $InsideLake)

$ErrorActionPreference = 'Stop'
$threads = $env:LEAN_NUM_THREADS
Push-Location -LiteralPath $PSScriptRoot
try {
    $env:LEAN_NUM_THREADS = '1'
    if (!$InsideLake) {
        [void][IO.Directory]::CreateDirectory((Join-Path $PSScriptRoot '.lake'))
        lake build *> .lake/verify-build.log
        if ($LASTEXITCODE -ne 0) {
            Get-Content .lake/verify-build.log -Tail 36
            throw 'Build failed. See .lake/verify-build.log'
        }
        Get-Content .lake/verify-build.log -Tail 1
        $shell = (Get-Process -Id $PID).Path
        lake env $shell -NoProfile -NonInteractive -File $PSCommandPath -InsideLake
        if ($LASTEXITCODE -ne 0) { throw 'Verification failed.' }
        return
    }
    $audit = @(lean -j1 Audit.lean)
    if ($LASTEXITCODE -ne 0) { $audit; throw 'Axiom or proof dependency check failed.' }
    $audit
    $statements = @(lean -j1 Statement.lean)
    if ($LASTEXITCODE -ne 0) { $statements; throw 'The application statements did not check.' }
    $examples = @(Select-String -Path 'Statement.lean' -Pattern '^example\b').Count
    if ($examples -ne 31) { throw 'Unexpected count of application statements.' }
    Write-Output "All $examples application statements passed."
    $paths = @(lean -j1 DependencyCheck.lean)
    if ($LASTEXITCODE -ne 0) { $paths; throw 'Conditional dependency check failed.' }
    $paths
    $signatures = @(lean -j1 Probe.lean)
    if ($LASTEXITCODE -ne 0) { $signatures; throw 'Public signature inspection failed.' }
    Write-Output 'The definitions and theorem signatures in Probe.lean checked.'
    $replay = @(lean -j1 --run Replay.lean)
    if ($LASTEXITCODE -ne 0) { $replay; throw 'Kernel replay failed.' }
    $replay
    if ($audit[0] -notmatch '^Checked (\d+) entries with (\d+) distinct names in (\d+) modules\.$') {
        throw 'Unexpected audit output.'
    }
    $entries = [int]$Matches[1]
    $count = [int]$Matches[2]
    $modules = [int]$Matches[3]
    if (($replay -join ' ') -notmatch 'Checked (\d+) identical theorem copies and excluded (\d+) executable recursion helpers\.') {
        throw 'Unexpected replay output.'
    }
    $copies = [int]$Matches[1]
    $helpers = [int]$Matches[2]
    $replayed = $count - $helpers
    $sources = 2 + @(Get-ChildItem -LiteralPath 'CheegerColding', 'Applications', '../KahlerRigidity' -Recurse -File -Filter '*.lean').Count
    if ($modules -ne $sources -or $entries -ne ($count + $copies) -or
        $replay -notcontains "Replayed $replayed distinct declarations in $modules modules." -or
        $audit -notcontains "Compiler recursion helpers outside the proof graph total $helpers.") {
        throw 'The combined source, audit and kernel replay counts disagree.'
    }
    Write-Output 'The combined source, audit and kernel replay counts agree.'
} finally {
    $env:LEAN_NUM_THREADS = $threads
    Pop-Location
}
