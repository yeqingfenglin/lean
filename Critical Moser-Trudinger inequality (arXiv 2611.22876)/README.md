# 临界 Moser–Trudinger 不等式的 Lean 形式化

本目录形式化了 Jie Deng、Xu-jia Wang 和 Bin Zhou 的论文 [Moser–Trudinger inequalities and the complex Monge–Ampère mean field equation](https://arxiv.org/abs/2611.22876v2) 中的临界幂指数不等式、单位球上的最优性、紧集体积与容量不等式，以及以递减逼近列表示的子水平集体积界。

本项目以 [HongyuChern/KE-ball-symmetry-lean](https://github.com/HongyuChern/KE-ball-symmetry-lean/tree/5f23b1b07ac8da97b5d6bf0ad2c609c007bcb2d8) 为基础，使用 Lean 4.33.1 和该仓库锁定的 mathlib、PshLines 等依赖。新证明集中在 [CriticalMT.lean](CriticalMT.lean) 与 [CriticalMT](CriticalMT) 目录。上游证明通过 Lake 直接引用。上游的 Challenge 文件是题目模板，证明导入的是 Solution。

## 结论和记号

写 $B_R=\{z\in\mathbb C^n: |z|<R\}$，$H_n=\sum_{j=1}^n 1/j$。设 $\Omega\subseteq B_R$，$n\ge 1$。对零边值的非零多重次调和函数 $u$，定义

$$
\mathcal E(u)=\frac{1}{n+1}\int_\Omega(-u)(i\partial\bar\partial u)^n,\qquad
\|u\|_{\mathcal H_0}=\mathcal E(u)^{1/(n+1)},\qquad
\alpha_n=\frac{2\pi n}{(n+1)^{1/n}}.
$$

主定理的光滑条件取 $u$ 在 $\overline\Omega$ 的某个开邻域上光滑，在 $\Omega$ 内多重次调和，在 $\partial\Omega$ 上取零。对一般有界开集，另有 Cegrell $\mathcal E_0$ 版本。结论为

$$
\int_\Omega \exp\!\left(\alpha_n
 \left|\frac{u}{\|u\|_{\mathcal H_0}}\right|^{(n+1)/n}\right)\,dV
 \le |B_R|\,C_n e^{H_n}.
$$

这里 $dV$ 是欧氏 Lebesgue 测度。光滑版直接写成 $-u$，一般域版用绝对值。Lean 已由比较原理证明两种写法在域内相同。积分按非负扩展实数积分表示。Lean 使用的函数是整个空间上的函数，只约束其在相应集合上的取值。

| 入口 | 内容 |
| --- | --- |
| [CriticalMT.critical_moser_trudinger](CriticalMT.lean) | 光滑、零边界、域内非零，结论带 $|B_R|$ |
| [CriticalMT.critical_domain](CriticalMT.lean) | 同一结论推广到一般有界开集上的 $\mathcal E_0$ |
| [CriticalMT.critical_ball](CriticalMT.lean) | 单位球 $\mathcal E^1$，能量至多 1，无对称性假设 |
| [CriticalMT.paper_sharp](CriticalMT/PaperSharp.lean) | 任意 $A>\alpha_n$ 和任意给定上界，光滑单位球反例 |
| [CriticalMT.paper_sharp_euclidean](CriticalMT/PowerSharp.lean) | 同一系数最优性，按欧氏体积表述 |
| [CriticalMT.paper_power_sharp](CriticalMT/PowerSharp.lean) | 对任意 $r>(n+1)/n$ 和任意 $a>0$，归一化指数积分无统一上界 |
| [CriticalMT.energy_pos_of_nonzero](CriticalMT/Nonzero.lean) | 由非零性、接触集比较和支配原理推出能量严格为正 |
| [CriticalMT.volume_capacity](CriticalMT.lean) | 球内任意紧集的体积与相对容量界，单独处理零容量 |
| [CriticalMT.sublevel_volume](CriticalMT.lean) | 一般域上 $\mathcal E_0$ 递减逼近列的质量一致有界时的子水平集体积界 |
| [CriticalMT.critical_of_log](CriticalMT/Ball.lean) | 各维数通用的尖锐对数型到临界幂指数型提升 |

KE-ball 采用 $dd^c_0=i\partial\bar\partial/(2\pi)$，其有界能量为 $E(u)=\int(-u)(dd_0^c u)^n$，球上体积归一为 1。因此 $(n+1)\mathcal E=(2\pi)^n E$，单位能量球上的临界系数是 $n$。[Normalization](CriticalMT/Normalization.lean) 从 $E$ 定义稿件的范数并验证系数换算，[Dilation](CriticalMT/Dilation.lean) 处理半径变换，[Euclidean](CriticalMT/Euclidean.lean) 换回欧氏体积。最优性由单位球上的光滑反例给出，说明整类域上的临界系数和幂次均无法提高。没有把反例移植到每个指定的固定域。右端 $C_n$ 只取一个显式可用值，未求最佳值。

## 证明与原稿的关系

保留稿件的对数估计、子水平集、障碍包络、接触集比较、能量增量和一般域次延拓。中间采用两个高度的离散估计，绕开容量函数的广义逆及一维换元。原稿的紧集体积与容量定理另有独立证明。本项目未逐条形式化流方法、平均场方程及极值函数问题。

1. **对数输入。** 当 $n\ge2$，直接使用上游 `KEBallComparator.Targets.criticalInequality`。把它用于 $(n+1)rw$，若 $-w\ge b$ 覆盖 $S$，归一化体积满足
   $$
   \mu(S)\le \exp\{H_n+r^{n+1}E(w)-(n+1)rb\},\qquad r>0.
   $$
   这一步见 [LogTest](CriticalMT/LogTest.lean)。维数一单独处理，见下文。
2. **同一份尾能量的两次使用。** 设 $E(u)\le1$、$s>0$，记 $T=\int(-u-s)_+(dd_0^c u)^n$。取截断 $p=\max(u,-s)$，有 $E(p)\le1-T$。另取 $v$ 为 $\min(u,2u+s)$ 下的多重次调和包络。由接触集控制和第一变分界，
   $$
   E(v)-E(u)\le(n+1)\int(u-v)(dd_0^c v)^n
      \le(n+1)2^n T.
   $$
   在 $-u\ge t>s$ 处有 $-v\ge 2t-s$。两次测试使接近最坏上界的不同高度受到同一个 $T$ 的限制。见 [Truncation](CriticalMT/Truncation.lean)、[Gap](CriticalMT/Gap.lean)、[Energy](CriticalMT/Energy.lean)。
3. **离散的临界求和。** 令 $s_k=(k/n)^{n/(n+1)}$、$a_k=e^k\mu\{-u\ge s_k\}$。在高度 $s_k$ 选择 $r$ 满足 $r^{n+1}=rs_k=k/n$。若 $k<l$ 且 $a_k,a_l>e^{H_n-D}$，令 $\tau=T/n$，则
   $$
   k\tau\le D,\qquad \frac{l-k}{2}\le D+(n+1)2^n\tau\, l.
   $$
   因而每个正整数 $D$ 对应的这类指标至多有 $[8(1+(n+1)2^n)+1]D$ 个。按 $D$ 分组求和，得到临界积分的一致上界。见 [Layers](CriticalMT/Layers.lean)、[Counting](CriticalMT/Counting.lean)、[Summation](CriticalMT/Summation.lean)。
4. **复维一。** [Disc](CriticalMT/Disc.lean) 用圆盘 Green 核的弱型估计代替上游的高维对数输入。[Green 核的超水平集](CriticalMT/DiscGreenLevel.lean) 面积至多为 $\pi e^{-t}$，积分后得到质量至多 $m$ 时 $\mu\{p\le-s\}\le e^{1-s/m}$。对 $0<s<b$ 取 [相对障碍](CriticalMT/Relative.lean)，其质量由 $s\,m\le E(u)$ 控制。令 $s\uparrow b$，同样得到第 1 步的测试估计，常数为 $H_1=1$。
5. **极限和推广。** [Extension](CriticalMT/Extension.lean) 用缩放、光滑逼近和 Fatou 引理传到 $\mathcal E^1(B)$。[Domain](CriticalMT/Domain.lean) 通过零延拓的包络把小域上的 $\mathcal E_0$ 势次延拓到单位球，能量不增。
6. **最优性。** [SharpReduction](CriticalMT/SharpReduction.lean) 将假想的超临界指数上界转回具有更小能量系数的对数不等式，与径向光滑反例矛盾。复维一用显式径向势。最后 [PaperSharp](CriticalMT/PaperSharp.lean) 归一化回 $\alpha_n$。[PowerSharp](CriticalMT/PowerSharp.lean) 用高幂在无穷远处压过临界幂的事实，推出幂次本身也最优。

## 体积、容量与质量

对紧集 $K\subset B$，以 $i\partial\bar\partial$ 定义相对容量，$\mu$ 为单位球的归一化体积。Lean 证明了

$
\mu(K)\le \exp\!\left(H_n-2\pi n\,\mathrm{Cap}(K,B)^{-1/n}\right).
$

容量为零时，结论直接为 $\mu(K)=0$。[CapacityFinite](CriticalMT/CapacityFinite.lean) 以所有取值在 $[-1,0]$ 内的多重次调和函数定义容量并证明有限性。[CapacityLimit](CriticalMT/CapacityLimit.lean) 只要求包络在 $K$ 上关于体积几乎处处不超过 $-1$。[CapacityObstacle](CriticalMT/CapacityObstacle.lean) 证明所得包络的 Monge–Ampère 测度集中在 $K$，因此它的总质量受通常的相对容量控制。[Capacity](CriticalMT/Capacity.lean) 结合质量估计得到结论。

若 $u_j\in\mathcal E_0(\Omega)$ 在 $\Omega\subset B_R$ 逐点递减到 $u$，且每个 $u_j$ 的总质量均不超过 $M>0$，则 [FiniteMass](CriticalMT/FiniteMass.lean) 给出对 $s>0$ 的估计

$
|\{u<-s\}|\le |B_R|\exp\!\left(H_n-\frac{2\pi n s}{M^{1/n}}\right).
$

这里的 $M$ 直接约束逼近列。没有额外证明它的最小值与一般 $\mathcal F$ 类极限函数的 Monge–Ampère 总质量相等。

## 复现

在包含 `lakefile.toml` 的此目录执行

```powershell
lake exe cache get
lake build +CriticalMT
lake env lean AuditMT.lean
```

已有 mathlib 缓存时可以省略第一步。初次构建还需要编译 KE-ball 的依赖。也可用 `lake build` 构建默认目标。审计文件会检查主要定理及关键中间结论的传递公理依赖，遇到 `propext`、`Classical.choice`、`Quot.sound` 以外的公理会报错。

