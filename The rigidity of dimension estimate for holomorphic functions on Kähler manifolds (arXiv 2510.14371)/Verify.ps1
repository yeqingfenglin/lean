# PowerShell 7, with the pinned Lean toolchain on PATH.
[CmdletBinding()]
param([switch] $ParentOnly, [switch] $InsideLake)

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
        if ($LASTEXITCODE -ne 0) { throw 'Paper library verification failed.' }
        if (!$ParentOnly) {
            $verify = Join-Path $PSScriptRoot 'Compactness/Verify.ps1'
            & $shell -NoProfile -NonInteractive -File $verify
            if ($LASTEXITCODE -ne 0) { throw 'Combined verification failed.' }
        }
        return
    }

    $audit = @(lean -j1 Audit.lean)
    if ($LASTEXITCODE -ne 0) { $audit; throw 'Axiom or proof dependency check failed.' }
    $audit
    $statements = @(lean -j1 Statement.lean)
    if ($LASTEXITCODE -ne 0) { $statements; throw 'The library statements did not check.' }
    Write-Output 'All six paper library statements passed.'
    $replay = @(lean -j1 --run Replay.lean)
    if ($LASTEXITCODE -ne 0) { $replay; throw 'Kernel replay failed.' }
    $replay

    if (($audit -join ' ') -notmatch 'Checked (\d+) declarations across (\d+) local modules\.') {
        throw 'Unexpected audit output.'
    }
    $entries = [int]$Matches[1]
    $modules = [int]$Matches[2]
    if (($audit -join ' ') -notmatch 'Found (\d+) distinct names, including (\d+) executable recursion helpers\.') {
        throw 'The audit did not report distinct names.'
    }
    $count = [int]$Matches[1]
    $helpers = [int]$Matches[2]
    if (($replay -join ' ') -notmatch 'Checked (\d+) identical theorem copies and excluded (\d+) executable recursion helpers\.') {
        throw 'Unexpected replay output.'
    }
    $copies = [int]$Matches[1]
    $excluded = [int]$Matches[2]
    $replayed = $count - $helpers
    $sources = 1 + @(Get-ChildItem -LiteralPath 'KahlerRigidity' -Recurse -File -Filter '*.lean').Count
    if ($modules -ne $sources -or $helpers -ne $excluded -or
        $entries -ne ($count + $copies) -or
        $replay -notcontains "Replayed $replayed distinct declarations in $modules modules.") {
        throw 'The source, audit and kernel replay counts disagree.'
    }
    Write-Output 'The paper library source, audit and kernel replay counts agree.'
} finally {
    $env:LEAN_NUM_THREADS = $threads
    Pop-Location
}
