module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasily E. Tarasov, "General Fractional
   Dynamics", arXiv:2510.17806 (v1), https://arxiv.org/abs/2510.17806, DOI:
   https://doi.org/10.3390/math9131464. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_17806.SoninKernels

import PaperLib.Analysis.FractionalCalculus.PrabhakarInversion

/-!
# General Fractional Calculus and Momenta of Arbitrary Order

Formalizes Section 5.1 ("General Fractional Calculus of Arbitrary Orders") and Section 5.2
("General Momenta of Arbitrary Orders") of Vasily E. Tarasov, *General Fractional Dynamics*,
arXiv:2510.17806v1:
1. **Luchko kernel pairs (`IsLuchkoPair`, `luchkoKernel`)**: the $n$-th order Luchko class
   $\mathcal{L}_{n, 0}$ of kernel pairs $(M, K)$ with $M \in C_{-1}(0, \infty)$,
   $K \in C_{-1, 0}(0, \infty)$, and $(M * K)(t) = h_n(t) = t^{n - 1} / (n - 1)!$ for $t > 0$;
   equivalence with the Sonin class $\mathcal{S}_{-1}$ at order $n = 1$; and Luchko's construction
   $M(t) = (\{1\}^{n - 1} * \mu)(t)$, $K(t) = \nu(t)$ from any Sonin pair
   $(\mu, \nu) \in \mathcal{S}_{-1}$.
2. **General fractional integral and derivatives of arbitrary order (`gfiOrd`, `gfdRLOrd`,
   `gfdCaputoOrd`)**: $I^{t, n}_{(M)}$, the $n$-th order Riemann–Liouville general fractional
   derivative $D^{t, n}_{(K)}$, and the $n$-th order Caputo general fractional derivative
   $D^{t, n, *}_{(K)}$, together with reduction to first-order operators at $n = 1$ and
   factorization through Riemann–Liouville fractional integration of order $n - 1$.
3. **First and Second Fundamental Theorems of General Fractional Calculus of Arbitrary Order**:
   left inversion identities $D^{t, n}_{(K)} I^{\tau, n}_{(M)} X = X$ on $C_{-1}(0, \infty)$ and
   $D^{t, n, *}_{(K)} I^{\tau, n}_{(M)} X = X$ on $C_{-1, (K)}(0, \infty)$, and right inversion
   identities
   $(I^{t, n}_{(M)} D^{\tau, n, *}_{(K)} X)(t) =
   X(t) - \sum_{k = 0}^{n - 1} X^{(k)}(0)\,h_{k + 1}(t)$
   on $C^n_{-1}(0, \infty)$ and $I^{t, n}_{(M)} D^{\tau, n}_{(K)} X = X$ on
   $C_{-1, (M)}(0, \infty)$.
4. **Generalized momenta of arbitrary orders (`genMomV`, `genMomP`, `genMomPStar`)**:
   $V_k(t) = (h_k * X)(t)$, $P_k(t) = (D^{t, k}_{(K)} X)(t)$, and $P^*_k(t) = X^{(k)}(t)$,
   together with the operator-momentum reduction relations
   $I^{t, n}_{(M)} X = I^{t, n - k}_{(M)} V_k$,
   $D^{t, n}_{(K)} X = \frac{\mathrm{d}^{n - k}}{\mathrm{d}t^{n - k}} P_k$, and
   $D^{t, n, *}_{(K)} X = D^{t, n - k, *}_{(K)} P^*_k$.

## Main declarations

- `Papers.«arxiv-2510.17806».IsLuchkoPair`,
  `Papers.«arxiv-2510.17806».IsLuchkoPair.one_iff_isSoninPair`: the Luchko class
  $\mathcal{L}_{n, 0}$ and its specialization to $\mathcal{S}_{-1}$ at $n = 1$.
- `Papers.«arxiv-2510.17806».luchkoKernel`,
  `Papers.«arxiv-2510.17806».isLuchkoPair_luchkoKernel`,
  `Papers.«arxiv-2510.17806».isLuchkoPair_powerKernel`: Luchko's iterated convolution kernel
  $(\{1\}^{n - 1} * \mu)(t)$ and construction of $\mathcal{L}_{n, 0}$ pairs from
  $\mathcal{S}_{-1}$.
- `Papers.«arxiv-2510.17806».gfiOrd`, `Papers.«arxiv-2510.17806».gfdRLOrd`,
  `Papers.«arxiv-2510.17806».gfdCaputoOrd`,
  `Papers.«arxiv-2510.17806».gfiOrd_luchkoKernel_eq_riemannLiouvilleIntegral_gfi`: arbitrary-order
  general fractional operators and Riemann–Liouville factorization.
- `Papers.«arxiv-2510.17806».gfdRLOrd_gfiOrd_eq`,
  `Papers.«arxiv-2510.17806».gfdCaputoOrd_gfiOrd_eq`,
  `Papers.«arxiv-2510.17806».gfiOrd_gfdCaputoOrd_eq`,
  `Papers.«arxiv-2510.17806».gfiOrd_gfdRLOrd_eq`: First and Second Fundamental Theorems of General
  Fractional Calculus of arbitrary order.
- `Papers.«arxiv-2510.17806».genMomV`, `Papers.«arxiv-2510.17806».genMomP`,
  `Papers.«arxiv-2510.17806».genMomPStar`,
  `Papers.«arxiv-2510.17806».gfiOrd_eq_gfiOrd_genMomV`,
  `Papers.«arxiv-2510.17806».gfdRLOrd_eq_iteratedDeriv_genMomP`,
  `Papers.«arxiv-2510.17806».gfdCaputoOrd_eq_gfdCaputoOrd_genMomPStar`: generalized momenta of
  arbitrary order and their operator reduction identities.
- `Papers.«arxiv-2510.17806».initPoly`,
  `Papers.«arxiv-2510.17806».iteratedDeriv_initPoly`,
  `Papers.«arxiv-2510.17806».contDiffAt_luchkoKernel`,
  `Papers.«arxiv-2510.17806».iteratedDeriv_luchkoKernel`: initial Taylor polynomial in the
  power-law basis and iterated derivatives and regularity of Luchko kernels.

## Source correspondence

* `GENERAL_FRACTIONAL_DYNAMICS_ForArXiV.tex` (Section 5.1–5.2,
  lines 1000–1280):
  - Definition 4 (`\label{DEF-Sonine}`, `\eqref{C(-10)}`, `\eqref{SonineCondition}`,
    lines 1009–1022): `IsSoninPair` (from `SoninKernels.lean`).
  - Definition 5 (`\label{DEF-Luchko}`, `\eqref{LuchkoCondition}`, lines 1026–1044):
    `IsLuchkoPair`, `isLuchkoPair_iff`, `IsLuchkoPair.one_iff_isSoninPair`.
  - Theorem 6 (`\label{Theorem-MK-1}`, `\eqref{Luchko-GFC2}`, lines 1051–1059):
    `luchkoKernel`, `luchkoKernel_add_one_eq_laplaceConv_one`, `isLuchkoPair_luchkoKernel`,
    `isLuchkoPair_powerKernel`.
  - Definition 6 (`\label{GFOperators}`, `\eqref{L-def-GFI}`, `\eqref{L-def-GFD-1}`,
    `\eqref{L-def-GFD-2}`, lines 1067–1090): `gfiOrd`, `gfdRLOrd`, `gfdCaputoOrd`,
    `gfiOrd_luchkoKernel_eq_riemannLiouvilleIntegral_gfi`.
  - Theorem 7 (`\label{Theorem-7}`, `\eqref{FTLn}`, `\eqref{FTCn}`, lines 1098–1112):
    `gfdRLOrd_gfiOrd_eq`, `gfdCaputoOrd_gfiOrd_eq`.
  - Theorem 8 (`\label{Theorem-8}`, `\eqref{2FTCn}`, `\eqref{2FTLn}`, lines 1114–1131):
    `gfiOrd_gfdCaputoOrd_eq`, `gfiOrd_gfdRLOrd_eq`.
  - Definition 7 (`\label{GFMomenta}`, `\eqref{P-GFI}`, `\eqref{P-GFD-1}`, `\eqref{P-GFD-2}`,
    `\eqref{P-GFD-0}`, lines 1142–1176): `genMomV`, `genMomP`, `genMomPStar`.
  - Theorem 9 (`\label{P-Theorem}`, `\eqref{V-GFI-Theorem}`, `\eqref{P-GFD-1-Theorem}`,
    `\eqref{P-GFD-2-Theorem}`, `\eqref{L-def-GFI-new}`, lines 1181–1278):
    `gfiOrd_eq_gfiOrd_genMomV`, `gfdRLOrd_eq_iteratedDeriv_genMomP`,
    `gfdCaputoOrd_eq_gfdCaputoOrd_genMomPStar`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff Nat Real Topology

namespace Papers.arxiv_2510_17806

/-! ### Luchko Set $\mathcal{L}_{n, 0}$ and Iterated Convolution Kernels -/

/-- A pair of kernels $(M, K)$ belongs to the $n$-th order Luchko set $\mathcal{L}_{n, 0}$ if
$n \ge 1$, $M \in C_{-1}(0, \infty)$, $K \in C_{-1, 0}(0, \infty)$, and
$(M * K)(t) = h_n(t) = t^{n - 1} / (n - 1)!$ for all $t > 0$. -/
def IsLuchkoPair (n : ℕ) (M K : ℝ → ℝ) : Prop :=
  1 ≤ n ∧ MemCnegOne M ∧ MemCab (-1) 0 K ∧ ∀ t > 0, laplaceConv M K t = powerKernel (n : ℝ) t

/-- Unfolding equivalence for `IsLuchkoPair`. -/
@[simp, grind =] theorem isLuchkoPair_iff {n : ℕ} {M K : ℝ → ℝ} :
    IsLuchkoPair n M K ↔
      1 ≤ n ∧ MemCnegOne M ∧ MemCab (-1) 0 K ∧
        ∀ t > 0, laplaceConv M K t = powerKernel (n : ℝ) t :=
  Iff.rfl

/-- Every Luchko kernel pair of order $n$ satisfies $1 \le n$. -/
theorem IsLuchkoPair.one_le {n : ℕ} {M K : ℝ → ℝ} (h : IsLuchkoPair n M K) :
    1 ≤ n :=
  h.1

/-- The first kernel $M$ of a Luchko pair $(M, K) \in \mathcal{L}_{n, 0}$ belongs to
$C_{-1}(0, \infty)$. -/
theorem IsLuchkoPair.memCnegOne_left {n : ℕ} {M K : ℝ → ℝ} (h : IsLuchkoPair n M K) :
    MemCnegOne M :=
  h.2.1

/-- The second kernel $K$ of a Luchko pair $(M, K) \in \mathcal{L}_{n, 0}$ belongs to
$C_{-1, 0}(0, \infty)$. -/
theorem IsLuchkoPair.memCab_right {n : ℕ} {M K : ℝ → ℝ} (h : IsLuchkoPair n M K) :
    MemCab (-1) 0 K :=
  h.2.2.1

/-- The second kernel $K$ of a Luchko pair $(M, K) \in \mathcal{L}_{n, 0}$ belongs to
$C_{-1}(0, \infty)$. -/
theorem IsLuchkoPair.memCnegOne_right {n : ℕ} {M K : ℝ → ℝ} (h : IsLuchkoPair n M K) :
    MemCnegOne K :=
  h.2.2.1.memCnegOne le_rfl

/-- For a Luchko pair $(M, K) \in \mathcal{L}_{n, 0}$ and $t > 0$,
$(M * K)(t) = h_n(t)$. -/
theorem IsLuchkoPair.laplaceConv_eq {n : ℕ} {M K : ℝ → ℝ} (h : IsLuchkoPair n M K)
    {t : ℝ} (ht : 0 < t) :
    laplaceConv M K t = powerKernel (n : ℝ) t :=
  h.2.2.2 t ht

/-- For a Luchko pair $(M, K) \in \mathcal{L}_{n, 0}$ and $t > 0$,
$(K * M)(t) = h_n(t)$. -/
theorem IsLuchkoPair.laplaceConv_comm_eq {n : ℕ} {M K : ℝ → ℝ} (h : IsLuchkoPair n M K)
    {t : ℝ} (ht : 0 < t) :
    laplaceConv K M t = powerKernel (n : ℝ) t := by
  rw [laplaceConv_comm]
  exact h.laplaceConv_eq ht

/-- Every Sonin pair $(M, K) \in \mathcal{S}_{-1}$ belongs to the first-order Luchko class
$\mathcal{L}_{1, 0}$. -/
theorem IsSoninPair.isLuchkoPair_one {M K : ℝ → ℝ} (h : IsSoninPair M K) :
    IsLuchkoPair 1 M K := by
  refine ⟨le_rfl, h.memCnegOne_left, h.2.1, fun t ht ↦ ?_⟩
  rw [Nat.cast_one, h.2.2 t ht, powerKernel_one ht]

/-- Under $M \in C_{-1, 0}(0, \infty)$, membership in the first-order Luchko class
$\mathcal{L}_{1, 0}$ is equivalent to membership in the Sonin class $\mathcal{S}_{-1}$. -/
theorem IsLuchkoPair.one_iff_isSoninPair {M K : ℝ → ℝ} (hM : MemCab (-1) 0 M) :
    IsLuchkoPair 1 M K ↔ IsSoninPair M K := by
  refine ⟨fun h ↦ ⟨hM, h.2.2.1, fun t ht ↦ ?_⟩, IsSoninPair.isLuchkoPair_one⟩
  have hconv := h.2.2.2 t ht
  rwa [Nat.cast_one, powerKernel_one ht] at hconv

/-- Luchko's $n$-th order kernel $M_n(t) = (\{1\}^{n - 1} * \mu)(t)$ associated to a kernel
$\mu$: equals $\mu(t)$ when $n \le 1$, and $(h_{n - 1} * \mu)(t)$ when $n \ge 2$. -/
noncomputable def luchkoKernel (n : ℕ) (μ : ℝ → ℝ) (t : ℝ) : ℝ :=
  if n ≤ 1 then μ t else laplaceConv (powerKernel ((n - 1 : ℕ) : ℝ)) μ t

/-- Definitional unfolding of `luchkoKernel`. -/
lemma luchkoKernel_def (n : ℕ) (μ : ℝ → ℝ) (t : ℝ) :
    luchkoKernel n μ t =
      if n ≤ 1 then μ t else laplaceConv (powerKernel ((n - 1 : ℕ) : ℝ)) μ t :=
  rfl

/-- For $n \le 1$, `luchkoKernel n μ` reduces to `μ`. -/
theorem luchkoKernel_of_le_one {n : ℕ} (hn : n ≤ 1) (μ : ℝ → ℝ) (t : ℝ) :
    luchkoKernel n μ t = μ t := by
  rw [luchkoKernel_def]
  split_ifs
  rfl

/-- At order $n = 1$, `luchkoKernel 1 μ` coincides with `μ`. -/
@[simp, grind =] theorem luchkoKernel_one (μ : ℝ → ℝ) (t : ℝ) :
    luchkoKernel 1 μ t = μ t :=
  luchkoKernel_of_le_one le_rfl μ t

/-- For $n \ge 2$, `luchkoKernel n μ` is the Laplace convolution $(h_{n - 1} * \mu)(t)$. -/
theorem luchkoKernel_of_two_le {n : ℕ} (hn : 2 ≤ n) (μ : ℝ → ℝ) (t : ℝ) :
    luchkoKernel n μ t = laplaceConv (powerKernel ((n - 1 : ℕ) : ℝ)) μ t := by
  rw [luchkoKernel_def]
  split_ifs with h
  · omega
  · rfl

/-- If $\mu \in C_{-1}(0, \infty)$, then `luchkoKernel n μ` belongs to $C_{-1}(0, \infty)$ for
every $n \in \mathbb{N}$. -/
theorem MemCnegOne.luchkoKernel {n : ℕ} {μ : ℝ → ℝ} (hμ : MemCnegOne μ) :
    MemCnegOne (Papers.arxiv_2510_17806.luchkoKernel n μ) := by
  by_cases h1 : n ≤ 1
  · have hfn : Papers.arxiv_2510_17806.luchkoKernel n μ = μ :=
      funext (luchkoKernel_of_le_one h1 μ)
    rwa [hfn]
  · have hn2 : 2 ≤ n := by omega
    have hpos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
    have hfn : Papers.arxiv_2510_17806.luchkoKernel n μ =
        Papers.arxiv_2510_17806.laplaceConv (powerKernel ((n - 1 : ℕ) : ℝ)) μ :=
      funext (luchkoKernel_of_two_le hn2 μ)
    rw [hfn]
    exact (memCnegOne_powerKernel hpos).laplaceConv hμ

/-- Semigroup action of power-law kernels on `luchkoKernel`: for $1 \le m$, $1 \le k$,
$\mu \in C_{-1}(0, \infty)$, and $t > 0$,
$(h_k * M_m)(t) = M_{m + k}(t)$. -/
theorem laplaceConv_powerKernel_luchkoKernel {m k : ℕ} {μ : ℝ → ℝ} {t : ℝ}
    (hm : 1 ≤ m) (hk : 1 ≤ k) (hμ : MemCnegOne μ) (ht : 0 < t) :
    laplaceConv (powerKernel (k : ℝ)) (luchkoKernel m μ) t = luchkoKernel (m + k) μ t := by
  have hmk : 2 ≤ m + k := by omega
  rcases eq_or_lt_of_le hm with rfl | hm2
  · have hfn : luchkoKernel 1 μ = μ := funext (luchkoKernel_one μ)
    rw [hfn, luchkoKernel_of_two_le hmk, Nat.add_sub_cancel_left]
  · have hm_ge : 2 ≤ m := hm2
    have hfn : luchkoKernel m μ = laplaceConv (powerKernel ((m - 1 : ℕ) : ℝ)) μ :=
      funext (luchkoKernel_of_two_le hm_ge μ)
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 1)
    rw [hfn,
      laplaceConv_assoc (memCnegOne_powerKernel hk_pos) (memCnegOne_powerKernel hm1_pos) hμ ht,
      luchkoKernel_of_two_le hmk]
    refine laplaceConv_congr_left fun u hu ↦ ?_
    rw [laplaceConv_powerKernel_powerKernel hk_pos hm1_pos hu.1]
    congr 1
    have hnat : k + (m - 1) = m + k - 1 := by omega
    exact_mod_cast hnat

/-- Commuted semigroup action of power-law kernels on `luchkoKernel`: for $1 \le m$, $1 \le k$,
$\mu \in C_{-1}(0, \infty)$, and $t > 0$,
$(M_m * h_k)(t) = M_{m + k}(t)$. -/
theorem laplaceConv_luchkoKernel_powerKernel {m k : ℕ} {μ : ℝ → ℝ} {t : ℝ}
    (hm : 1 ≤ m) (hk : 1 ≤ k) (hμ : MemCnegOne μ) (ht : 0 < t) :
    laplaceConv (luchkoKernel m μ) (powerKernel (k : ℝ)) t = luchkoKernel (m + k) μ t := by
  rw [laplaceConv_comm]
  exact laplaceConv_powerKernel_luchkoKernel hm hk hμ ht

/-- Recursive convolution representation of `luchkoKernel`: for $1 \le n$,
$\mu \in C_{-1}(0, \infty)$, and $t > 0$,
$M_{n + 1}(t) = (1 * M_n)(t)$. -/
theorem luchkoKernel_add_one_eq_laplaceConv_one {n : ℕ} {μ : ℝ → ℝ} {t : ℝ}
    (hn : 1 ≤ n) (hμ : MemCnegOne μ) (ht : 0 < t) :
    luchkoKernel (n + 1) μ t = laplaceConv (fun _ ↦ 1) (luchkoKernel n μ) t := by
  rw [← laplaceConv_powerKernel_luchkoKernel hn le_rfl hμ ht]
  refine laplaceConv_congr_left fun u hu ↦ ?_
  rw [Nat.cast_one, powerKernel_one hu.1]

/-- Luchko's construction of an $n$-th order Luchko pair from a Sonin pair: if $1 \le n$ and
$(\mu, \nu) \in \mathcal{S}_{-1}$, then
$(M_n, \nu) = (\{1\}^{n - 1} * \mu, \nu) \in \mathcal{L}_{n, 0}$. -/
theorem isLuchkoPair_luchkoKernel {n : ℕ} {μ ν : ℝ → ℝ}
    (hn : 1 ≤ n) (hμν : IsSoninPair μ ν) :
    IsLuchkoPair n (luchkoKernel n μ) ν := by
  refine ⟨hn, hμν.memCnegOne_left.luchkoKernel, hμν.2.1, fun t ht ↦ ?_⟩
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have hfn : luchkoKernel 1 μ = μ := funext (luchkoKernel_one μ)
    rw [hfn, Nat.cast_one, hμν.2.2 t ht, powerKernel_one ht]
  · have hn_ge : 2 ≤ n := hn2
    have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
    have hfn : luchkoKernel n μ = laplaceConv (powerKernel ((n - 1 : ℕ) : ℝ)) μ :=
      funext (luchkoKernel_of_two_le hn_ge μ)
    rw [hfn, ← laplaceConv_assoc (memCnegOne_powerKernel hn1_pos)
      hμν.memCnegOne_left hμν.memCnegOne_right ht]
    have hconv : EqOn (laplaceConv μ ν) (powerKernel 1) (Ioo 0 t) := fun u hu ↦ by
      rw [hμν.2.2 u hu.1, powerKernel_one hu.1]
    rw [laplaceConv_congr hconv,
      laplaceConv_powerKernel_powerKernel hn1_pos zero_lt_one ht]
    congr 1
    have hnat : (n - 1) + 1 = n := Nat.sub_add_cancel hn
    exact_mod_cast hnat

/-- For $1 \le n$ and $0 < \alpha < 1$, the power-law kernels
$(h_{n - 1 + \alpha}, h_{1 - \alpha})$ form a Luchko pair in $\mathcal{L}_{n, 0}$. -/
theorem isLuchkoPair_powerKernel {n : ℕ} {α : ℝ}
    (hn : 1 ≤ n) (hα0 : 0 < α) (hα1 : α < 1) :
    IsLuchkoPair n (powerKernel ((n : ℝ) - 1 + α)) (powerKernel (1 - α)) := by
  have hn_cast : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  refine ⟨hn, memCnegOne_powerKernel (by linarith),
    memCab_powerKernel (by linarith) (by linarith), fun t ht ↦ ?_⟩
  rw [laplaceConv_powerKernel_powerKernel (by linarith) (by linarith) ht]
  congr 1
  ring

/-! ### General Fractional Integral and Derivatives of Arbitrary Order -/

/-- General fractional integral of arbitrary order $n$:
$(I^{t, n}_{(M)} X)(t) = (M * X)(t) = \int_{(0, t)} M(t - \tau)\,X(\tau)\,\mathrm{d}\tau$. -/
noncomputable def gfiOrd (_n : ℕ) (M X : ℝ → ℝ) (t : ℝ) : ℝ :=
  laplaceConv M X t

/-- Definitional unfolding of `gfiOrd`. -/
lemma gfiOrd_def (n : ℕ) (M X : ℝ → ℝ) (t : ℝ) :
    gfiOrd n M X t = laplaceConv M X t :=
  rfl

/-- General fractional derivative of Riemann–Liouville type of order $n$:
$(D^{t, n}_{(K)} X)(t) = \frac{\mathrm{d}^n}{\mathrm{d}t^n}(K * X)(t)$. -/
noncomputable def gfdRLOrd (n : ℕ) (K X : ℝ → ℝ) (t : ℝ) : ℝ :=
  iteratedDeriv n (laplaceConv K X) t

/-- Definitional unfolding of `gfdRLOrd`. -/
lemma gfdRLOrd_def (n : ℕ) (K X : ℝ → ℝ) (t : ℝ) :
    gfdRLOrd n K X t = iteratedDeriv n (laplaceConv K X) t :=
  rfl

/-- General fractional derivative of Caputo type of order $n$:
$(D^{t, n, *}_{(K)} X)(t) = (K * X^{(n)})(t) =
\int_{(0, t)} K(t - \tau)\,X^{(n)}(\tau)\,\mathrm{d}\tau$. -/
noncomputable def gfdCaputoOrd (n : ℕ) (K X : ℝ → ℝ) (t : ℝ) : ℝ :=
  laplaceConv K (iteratedDeriv n X) t

/-- Definitional unfolding of `gfdCaputoOrd`. -/
lemma gfdCaputoOrd_def (n : ℕ) (K X : ℝ → ℝ) (t : ℝ) :
    gfdCaputoOrd n K X t = laplaceConv K (iteratedDeriv n X) t :=
  rfl

/-- At order $n = 1$, `gfiOrd 1` coincides with the first-order general fractional integral
`gfi`. -/
@[simp, grind =] theorem gfiOrd_one (M X : ℝ → ℝ) (t : ℝ) :
    gfiOrd 1 M X t = gfi M X t :=
  rfl

/-- At order $n = 1$, `gfdRLOrd 1` coincides with the first-order Riemann–Liouville general
fractional derivative `gfdRL`. -/
@[simp, grind =] theorem gfdRLOrd_one (K X : ℝ → ℝ) (t : ℝ) :
    gfdRLOrd 1 K X t = gfdRL K X t := by
  rw [gfdRLOrd_def, gfdRL_def, iteratedDeriv_one]

/-- At order $n = 1$, `gfdCaputoOrd 1` coincides with the first-order Caputo general fractional
derivative `gfdCaputo`. -/
@[simp, grind =] theorem gfdCaputoOrd_one (K X : ℝ → ℝ) (t : ℝ) :
    gfdCaputoOrd 1 K X t = gfdCaputo K X t := by
  rw [gfdCaputoOrd_def, gfdCaputo_def, iteratedDeriv_one]

/-- For $M, X \in C_{-1}(0, \infty)$, the $n$-th order general fractional integral
`gfiOrd n M X` belongs to $C_{-1}(0, \infty)$. -/
theorem MemCnegOne.gfiOrd {n : ℕ} {M X : ℝ → ℝ} (hM : MemCnegOne M) (hX : MemCnegOne X) :
    MemCnegOne (Papers.arxiv_2510_17806.gfiOrd n M X) :=
  hM.laplaceConv hX

/-- Factorization of the $n$-th order general fractional integral with Luchko kernel
$M_n = h_{n - 1} * \mu$ for $n \ge 2$:
$(I^{t, n}_{(M_n)} X)(t) = (I_{0^+}^{n - 1} I^\tau_{(\mu)} X)(t)$ for $t > 0$. -/
theorem gfiOrd_luchkoKernel_eq_riemannLiouvilleIntegral_gfi {n : ℕ} {μ X : ℝ → ℝ} {t : ℝ}
    (hn : 2 ≤ n) (hμ : MemCnegOne μ) (hX : MemCnegOne X) (ht : 0 < t) :
    gfiOrd n (luchkoKernel n μ) X t =
      MeasureTheory.riemannLiouvilleIntegral ((n - 1 : ℕ) : ℝ) 0 (gfi μ X) t := by
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
  have hfn : luchkoKernel n μ = laplaceConv (powerKernel ((n - 1 : ℕ) : ℝ)) μ :=
    funext (luchkoKernel_of_two_le hn μ)
  rw [gfiOrd_def, hfn,
    ← laplaceConv_assoc (memCnegOne_powerKernel hn1_pos) hμ hX ht,
    laplaceConv_powerKernel_eq_riemannLiouvilleIntegral]
  rfl

/-- For a Luchko pair $(M, K) \in \mathcal{L}_{n, 0}$, $X \in C_{-1}(0, \infty)$, and $t > 0$,
convolving $K$ with $I^{t, n}_{(M)} X$ yields the $n$-fold Riemann–Liouville integral
$(h_n * X)(t) = (I_{0^+}^n X)(t)$. -/
theorem laplaceConv_powerKernel_luchkoPair {n : ℕ} {M K X : ℝ → ℝ} {t : ℝ}
    (hMK : IsLuchkoPair n M K) (hX : MemCnegOne X) (ht : 0 < t) :
    laplaceConv K (gfiOrd n M X) t = MeasureTheory.riemannLiouvilleIntegral (n : ℝ) 0 X t := by
  change laplaceConv K (laplaceConv M X) t = _
  rw [laplaceConv_assoc hMK.memCnegOne_right hMK.memCnegOne_left hX ht]
  have hKM : EqOn (laplaceConv K M) (powerKernel (n : ℝ)) (Ioo 0 t) := fun u hu ↦
    hMK.laplaceConv_comm_eq hu.1
  rw [laplaceConv_congr_left hKM, laplaceConv_powerKernel_eq_riemannLiouvilleIntegral]

/-- For a Luchko pair $(M, K) \in \mathcal{L}_{n, 0}$, $X \in C_{-1}(0, \infty)$, and $t > 0$,
convolving $M$ with $K * X$ yields $(h_n * X)(t) = (I_{0^+}^n X)(t)$. -/
theorem laplaceConv_luchkoPair_eq_riemannLiouvilleIntegral {n : ℕ} {M K X : ℝ → ℝ} {t : ℝ}
    (hMK : IsLuchkoPair n M K) (hX : MemCnegOne X) (ht : 0 < t) :
    laplaceConv M (laplaceConv K X) t = MeasureTheory.riemannLiouvilleIntegral (n : ℝ) 0 X t := by
  rw [laplaceConv_assoc hMK.memCnegOne_left hMK.memCnegOne_right hX ht]
  have hMK_eq : EqOn (laplaceConv M K) (powerKernel (n : ℝ)) (Ioo 0 t) := fun u hu ↦
    hMK.laplaceConv_eq hu.1
  rw [laplaceConv_congr_left hMK_eq, laplaceConv_powerKernel_eq_riemannLiouvilleIntegral]

/-! ### First and Second Fundamental Theorems of General Fractional Calculus of Arbitrary Order -/

/-- **First Fundamental Theorem of General Fractional Calculus of Arbitrary Order
(Riemann–Liouville form)**: for a Luchko pair $(M, K) \in \mathcal{L}_{n, 0}$,
$X \in C_{-1}(0, \infty)$, and $t > 0$,
$(D^{t, n}_{(K)} I^{\tau, n}_{(M)} X)(t) = X(t)$. -/
theorem gfdRLOrd_gfiOrd_eq {n : ℕ} {M K X : ℝ → ℝ}
    (hMK : IsLuchkoPair n M K) (hX : MemCnegOne X) {t : ℝ} (ht : 0 < t) :
    gfdRLOrd n K (gfiOrd n M X) t = X t := by
  have hn : (n - 1) + 1 = n := Nat.sub_add_cancel hMK.one_le
  have hev : laplaceConv K (gfiOrd n M X) =ᶠ[𝓝 t]
      MeasureTheory.riemannLiouvilleIntegral (((n - 1) + 1 : ℕ) : ℝ) 0 X := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    rw [hn]
    exact laplaceConv_powerKernel_luchkoPair hMK hX (mem_Ioi.mp hs)
  rw [gfdRLOrd_def, hev.iteratedDeriv_eq, ← hn]
  exact MeasureTheory.iteratedDeriv_riemannLiouvilleIntegral_succ (n - 1)
    (a := 0) (b := t + 1) ⟨ht, lt_add_one t⟩
    (hX.continuousOn_Ioi.mono Ioo_subset_Ioi_self)
    (hX.intervalIntegrable (by linarith))

/-- **First Fundamental Theorem of General Fractional Calculus of Arbitrary Order (Caputo form)**:
for a Luchko pair $(M, K) \in \mathcal{L}_{n, 0}$, $X \in C_{-1, (K)}(0, \infty)$, and $t > 0$,
$(D^{t, n, *}_{(K)} I^{\tau, n}_{(M)} X)(t) = X(t)$. -/
theorem gfdCaputoOrd_gfiOrd_eq {n : ℕ} {M K X : ℝ → ℝ}
    (hMK : IsLuchkoPair n M K) (hX : MemCnegOneKernel K X) {t : ℝ} (ht : 0 < t) :
    gfdCaputoOrd n K (gfiOrd n M X) t = X t := by
  rcases hX with ⟨Y, hY, hXY⟩
  have hn : (n - 1) + 1 = n := Nat.sub_add_cancel hMK.one_le
  have hderiv : ∀ s > 0, iteratedDeriv n (gfiOrd n M X) s = Y s := fun s hs ↦ by
    have hev : gfiOrd n M X =ᶠ[𝓝 s]
        MeasureTheory.riemannLiouvilleIntegral (((n - 1) + 1 : ℕ) : ℝ) 0 Y := by
      filter_upwards [Ioi_mem_nhds hs] with u hu
      have hu' : 0 < u := mem_Ioi.mp hu
      rw [hn, gfiOrd_def, laplaceConv_congr (fun τ hτ ↦ hXY τ hτ.1)]
      exact laplaceConv_luchkoPair_eq_riemannLiouvilleIntegral hMK hY hu'
    rw [hev.iteratedDeriv_eq, ← hn]
    exact MeasureTheory.iteratedDeriv_riemannLiouvilleIntegral_succ (n - 1)
      (a := 0) (b := s + 1) ⟨hs, lt_add_one s⟩
      (hY.continuousOn_Ioi.mono Ioo_subset_Ioi_self)
      (hY.intervalIntegrable (by linarith))
  rw [gfdCaputoOrd_def, laplaceConv_congr (fun τ hτ ↦ hderiv τ hτ.1), ← hXY t ht]

/-- Monotonicity of the higher-order Luchko space $C^m_{-1}(0, \infty)$: if
$X \in C^{m + 1}_{-1}(0, \infty)$, then $X \in C^m_{-1}(0, \infty)$. -/
theorem MemCmNegOne.of_succ {m : ℕ} {X : ℝ → ℝ} (hX : MemCmNegOne (m + 1) X) :
    MemCmNegOne m X :=
  ⟨hX.1,
    memCnegOne_of_continuousOn_Ici (hX.2.2.1 m (Nat.lt_succ_self m)),
    fun k hk ↦ hX.2.2.1 k (lt_trans hk (Nat.lt_succ_self m)),
    fun k hk ↦ hX.2.2.2 k (lt_trans hk (Nat.lt_succ_self m))⟩

private lemma laplaceConv_powerKernel_one_hasDerivAt {f f' : ℝ → ℝ} {t : ℝ}
    (hf_cont : ContinuousOn f (Ici 0))
    (hf_deriv : ∀ s > 0, HasDerivAt f (f' s) s)
    (hf'_mem : MemCnegOne f') (ht : 0 < t) :
    laplaceConv (powerKernel 1) f' t = f t - f 0 := by
  have h1 : EqOn (powerKernel 1) (fun _ ↦ 1) (Ioo 0 t) := fun u hu ↦ powerKernel_one hu.1
  rw [laplaceConv_congr_left h1, laplaceConv_eq_intervalIntegral ht.le]
  have hmul : (∫ τ in (0 : ℝ)..t, 1 * f' τ) = ∫ τ in (0 : ℝ)..t, f' τ := by
    simp only [one_mul]
  rw [hmul]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.le
    (hf_cont.mono Icc_subset_Ici_self)
    (fun s hs ↦ hf_deriv s hs.1)
    (hf'_mem.intervalIntegrable ht.le)

/-- Taylor formula with power-law convolution remainder on $C^n_{-1}(0, \infty)$: for $1 \le n$,
$X \in C^n_{-1}(0, \infty)$, and $t > 0$,
$(h_n * X^{(n)})(t) = X(t) - \sum_{k = 0}^{n - 1} X^{(k)}(0)\,h_{k + 1}(t)$. -/
theorem laplaceConv_powerKernel_eq_iteratedIntegral {n : ℕ} {X : ℝ → ℝ}
    (hn : 1 ≤ n) (hX : MemCmNegOne n X) {t : ℝ} (ht : 0 < t) :
    laplaceConv (powerKernel (n : ℝ)) (iteratedDeriv n X) t =
      X t - ∑ k ∈ Finset.range n, iteratedDeriv k X 0 * powerKernel ((k + 1 : ℕ) : ℝ) t := by
  induction n, hn using Nat.le_induction generalizing t with
  | base =>
    have hftc := laplaceConv_powerKernel_one_hasDerivAt
      (f := iteratedDeriv 0 X) (f' := iteratedDeriv 1 X)
      (hX.2.2.1 0 zero_lt_one) (hX.2.2.2 0 zero_lt_one) hX.2.1 ht
    simp only [Nat.cast_one, Finset.range_one, Finset.sum_singleton, zero_add,
      iteratedDeriv_zero, powerKernel_one ht, mul_one] at hftc ⊢
    exact hftc
  | succ m hm ih =>
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hpow : EqOn (powerKernel ((m + 1 : ℕ) : ℝ))
        (laplaceConv (powerKernel (m : ℝ)) (powerKernel 1)) (Ioo 0 t) := fun u hu ↦ by
      rw [laplaceConv_powerKernel_powerKernel hm_pos zero_lt_one hu.1]
      congr 1
      push_cast
      ring
    rw [laplaceConv_congr_left hpow,
      ← laplaceConv_assoc (memCnegOne_powerKernel hm_pos)
        (memCnegOne_powerKernel zero_lt_one) hX.2.1 ht,
      laplaceConv_powerKernel_eq_riemannLiouvilleIntegral]
    let f : ℝ → ℝ := iteratedDeriv m X
    let g : ℝ → ℝ := fun _ ↦ iteratedDeriv m X 0
    have hinner : EqOn (laplaceConv (powerKernel 1) (iteratedDeriv (m + 1) X))
        (f - g) (Ioo 0 t) := fun τ hτ ↦
      laplaceConv_powerKernel_one_hasDerivAt
        (hX.2.2.1 m (Nat.lt_succ_self m)) (hX.2.2.2 m (Nat.lt_succ_self m)) hX.2.1 hτ.1
    have hf_rl : MeasureTheory.RiemannLiouvilleIntegrable (m : ℝ) 0 f t :=
      ((hX.2.2.1 m (Nat.lt_succ_self m)).mono Icc_subset_Ici_self).riemannLiouvilleIntegrable hm_pos
    have hg_rl : MeasureTheory.RiemannLiouvilleIntegrable (m : ℝ) 0 g t :=
      continuousOn_const.riemannLiouvilleIntegrable hm_pos
    have hg_eval : MeasureTheory.riemannLiouvilleIntegral (m : ℝ) 0 g t =
        iteratedDeriv m X 0 * powerKernel ((m + 1 : ℕ) : ℝ) t := by
      rw [← laplaceConv_powerKernel_eq_riemannLiouvilleIntegral]
      have hg_congr : EqOn g (fun τ ↦ iteratedDeriv m X 0 * powerKernel 1 τ) (Ioo 0 t) :=
        fun τ hτ ↦ by dsimp [g]; rw [powerKernel_one hτ.1, mul_one]
      rw [laplaceConv_congr hg_congr, laplaceConv_const_mul,
        laplaceConv_powerKernel_powerKernel hm_pos zero_lt_one ht]
      congr 2
      push_cast
      ring
    rw [MeasureTheory.riemannLiouvilleIntegral_congr hinner,
      MeasureTheory.riemannLiouvilleIntegral_sub hf_rl hg_rl,
      ← laplaceConv_powerKernel_eq_riemannLiouvilleIntegral,
      ih hX.of_succ ht, hg_eval, Finset.sum_range_succ]
    ring

/-- **Second Fundamental Theorem of General Fractional Calculus of Arbitrary Order (Caputo form)**:
for a Luchko pair $(M, K) \in \mathcal{L}_{n, 0}$, $X \in C^n_{-1}(0, \infty)$, and $t > 0$,
$(I^{t, n}_{(M)} D^{\tau, n, *}_{(K)} X)(t) =
X(t) - \sum_{k = 0}^{n - 1} X^{(k)}(0)\,h_{k + 1}(t)$. -/
theorem gfiOrd_gfdCaputoOrd_eq {n : ℕ} {M K X : ℝ → ℝ}
    (hMK : IsLuchkoPair n M K) (hX : MemCmNegOne n X) {t : ℝ} (ht : 0 < t) :
    gfiOrd n M (gfdCaputoOrd n K X) t =
      X t - ∑ k ∈ Finset.range n, iteratedDeriv k X 0 * powerKernel ((k + 1 : ℕ) : ℝ) t := by
  change laplaceConv M (laplaceConv K (iteratedDeriv n X)) t = _
  rw [laplaceConv_assoc hMK.memCnegOne_left hMK.memCnegOne_right hX.2.1 ht,
    laplaceConv_congr_left (fun u hu ↦ hMK.laplaceConv_eq hu.1)]
  exact laplaceConv_powerKernel_eq_iteratedIntegral hMK.one_le hX ht

/-- **Second Fundamental Theorem of General Fractional Calculus of Arbitrary Order
(Riemann–Liouville form)**: for a Luchko pair $(M, K) \in \mathcal{L}_{n, 0}$,
$X \in C_{-1, (M)}(0, \infty)$, and $t > 0$,
$(I^{t, n}_{(M)} D^{\tau, n}_{(K)} X)(t) = X(t)$. -/
theorem gfiOrd_gfdRLOrd_eq {n : ℕ} {M K X : ℝ → ℝ}
    (hMK : IsLuchkoPair n M K) (hX : MemCnegOneKernel M X) {t : ℝ} (ht : 0 < t) :
    gfiOrd n M (gfdRLOrd n K X) t = X t := by
  rcases hX with ⟨Y, hY, hXY⟩
  have hgfd : ∀ s > 0, gfdRLOrd n K X s = Y s := fun s hs ↦ by
    have hev : laplaceConv K X =ᶠ[𝓝 s] laplaceConv K (gfiOrd n M Y) := by
      filter_upwards [Ioi_mem_nhds hs] with u _
      exact laplaceConv_congr fun τ hτ ↦ hXY τ hτ.1
    rw [gfdRLOrd_def, hev.iteratedDeriv_eq, ← gfdRLOrd_def]
    exact gfdRLOrd_gfiOrd_eq hMK hY hs
  rw [gfiOrd_def, laplaceConv_congr (fun τ hτ ↦ hgfd τ hτ.1), ← hXY t ht]

/-! ### Generalized Momenta of Arbitrary Orders -/

/-- Generalized integral momentum $V_k(t)$: equals $X(t)$ for $k = 0$, and
$(I^{t, k}_{(h)} X)(t) = (h_k * X)(t) = \int_{(0, t)} h_k(t - \tau)\,X(\tau)\,\mathrm{d}\tau$ for
$k \ge 1$. -/
noncomputable def genMomV (k : ℕ) (X : ℝ → ℝ) (t : ℝ) : ℝ :=
  if k = 0 then X t else laplaceConv (powerKernel (k : ℝ)) X t

/-- Definitional unfolding of `genMomV`. -/
lemma genMomV_def (k : ℕ) (X : ℝ → ℝ) (t : ℝ) :
    genMomV k X t = if k = 0 then X t else laplaceConv (powerKernel (k : ℝ)) X t :=
  rfl

/-- At order $k = 0$, $V_0(t) = X(t)$. -/
@[simp, grind =] theorem genMomV_zero (X : ℝ → ℝ) (t : ℝ) :
    genMomV 0 X t = X t :=
  rfl

/-- For $k \ge 1$, $V_k(t) = (h_k * X)(t)$. -/
theorem genMomV_of_pos {k : ℕ} (hk : 0 < k) (X : ℝ → ℝ) (t : ℝ) :
    genMomV k X t = laplaceConv (powerKernel (k : ℝ)) X t := by
  rw [genMomV_def]
  split_ifs with h
  · omega
  · rfl

/-- For $k \ge 1$, $V_k(t)$ coincides with the $k$-th order left-sided Riemann–Liouville integral
$(I_{0^+}^k X)(t)$. -/
theorem genMomV_eq_riemannLiouvilleIntegral {k : ℕ} (hk : 0 < k) (X : ℝ → ℝ) (t : ℝ) :
    genMomV k X t = MeasureTheory.riemannLiouvilleIntegral (k : ℝ) 0 X t := by
  rw [genMomV_of_pos hk, laplaceConv_powerKernel_eq_riemannLiouvilleIntegral]

/-- If $X \in C_{-1}(0, \infty)$, then $V_k \in C_{-1}(0, \infty)$ for every $k \in \mathbb{N}$. -/
theorem MemCnegOne.genMomV {k : ℕ} {X : ℝ → ℝ} (hX : MemCnegOne X) :
    MemCnegOne (Papers.arxiv_2510_17806.genMomV k X) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact hX
  · have hfn : Papers.arxiv_2510_17806.genMomV k X =
        Papers.arxiv_2510_17806.laplaceConv (powerKernel (k : ℝ)) X :=
      funext (genMomV_of_pos hk X)
    rw [hfn]
    exact (memCnegOne_powerKernel (by exact_mod_cast hk)).laplaceConv hX

/-- Generalized Riemann–Liouville fractional momentum $P_k(t)$: equals $X(t)$ for $k = 0$, and
$(D^{t, k}_{(K)} X)(t) = \frac{\mathrm{d}^k}{\mathrm{d}t^k}(K * X)(t)$ for $k \ge 1$. -/
noncomputable def genMomP (k : ℕ) (K X : ℝ → ℝ) (t : ℝ) : ℝ :=
  if k = 0 then X t else gfdRLOrd k K X t

/-- Definitional unfolding of `genMomP`. -/
lemma genMomP_def (k : ℕ) (K X : ℝ → ℝ) (t : ℝ) :
    genMomP k K X t = if k = 0 then X t else gfdRLOrd k K X t :=
  rfl

/-- At order $k = 0$, $P_0(t) = X(t)$. -/
@[simp, grind =] theorem genMomP_zero (K X : ℝ → ℝ) (t : ℝ) :
    genMomP 0 K X t = X t :=
  rfl

/-- For $k \ge 1$, $P_k(t) = (D^{t, k}_{(K)} X)(t)$. -/
theorem genMomP_of_pos {k : ℕ} (hk : 0 < k) (K X : ℝ → ℝ) (t : ℝ) :
    genMomP k K X t = gfdRLOrd k K X t := by
  rw [genMomP_def]
  split_ifs with h
  · omega
  · rfl

/-- Generalized differential momentum $P^*_k(t) = X^{(k)}(t) =
\frac{\mathrm{d}^k}{\mathrm{d}t^k} X(t)$. -/
noncomputable def genMomPStar (k : ℕ) (X : ℝ → ℝ) (t : ℝ) : ℝ :=
  iteratedDeriv k X t

/-- Definitional unfolding of `genMomPStar`. -/
lemma genMomPStar_def (k : ℕ) (X : ℝ → ℝ) (t : ℝ) :
    genMomPStar k X t = iteratedDeriv k X t :=
  rfl

/-- At order $k = 0$, $P^*_0(t) = X(t)$. -/
@[simp, grind =] theorem genMomPStar_zero (X : ℝ → ℝ) (t : ℝ) :
    genMomPStar 0 X t = X t := by
  rw [genMomPStar_def, iteratedDeriv_zero]

private lemma iteratedDeriv_iteratedDeriv (m k : ℕ) (f : ℝ → ℝ) :
    iteratedDeriv m (iteratedDeriv k f) = iteratedDeriv (m + k) f := by
  rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate,
    Function.iterate_add_apply]

/-- **General fractional integral reduction via generalized momenta $V_k$**: for $k < n$,
$\mu, X \in C_{-1}(0, \infty)$, Luchko kernel $M_m = \{1\}^{m - 1} * \mu$, and $t > 0$,
$(I^{t, n}_{(M_n)} X)(t) = (I^{t, n - k}_{(M_{n - k})} V_k)(t)$. -/
theorem gfiOrd_eq_gfiOrd_genMomV {n k : ℕ} {μ X : ℝ → ℝ} {t : ℝ}
    (hk : k < n) (hμ : MemCnegOne μ) (hX : MemCnegOne X) (ht : 0 < t) :
    gfiOrd n (luchkoKernel n μ) X t =
      gfiOrd (n - k) (luchkoKernel (n - k) μ) (genMomV k X) t := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · rfl
  · have hnk : 1 ≤ n - k := by omega
    have hk1 : 1 ≤ k := hk_pos
    have hfn : genMomV k X = laplaceConv (powerKernel (k : ℝ)) X :=
      funext (genMomV_of_pos hk_pos X)
    rw [gfiOrd_def, gfiOrd_def, hfn,
      laplaceConv_assoc hμ.luchkoKernel (memCnegOne_powerKernel (by exact_mod_cast hk_pos)) hX ht]
    refine (laplaceConv_congr_left fun u hu ↦ ?_).symm
    rw [laplaceConv_luchkoKernel_powerKernel hnk hk1 hμ hu.1, Nat.sub_add_cancel hk.le]

/-- **Riemann–Liouville general fractional derivative reduction via generalized momenta $P_k$**:
for $1 \le k \le n$, kernels/functions $K, X : \mathbb{R} \to \mathbb{R}$, and $t \in \mathbb{R}$,
$(D^{t, n}_{(K)} X)(t) = \frac{\mathrm{d}^{n - k}}{\mathrm{d}t^{n - k}} P_k(t)$. -/
theorem gfdRLOrd_eq_iteratedDeriv_genMomP {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (K X : ℝ → ℝ) (t : ℝ) :
    gfdRLOrd n K X t = iteratedDeriv (n - k) (genMomP k K X) t := by
  have hfn : genMomP k K X = iteratedDeriv k (laplaceConv K X) :=
    funext (genMomP_of_pos hk1 K X)
  rw [hfn, gfdRLOrd_def, iteratedDeriv_iteratedDeriv, Nat.sub_add_cancel hkn]

/-- **Caputo general fractional derivative reduction via generalized momenta $P^*_k$**:
for $k \le n$, kernels/functions $K, X : \mathbb{R} \to \mathbb{R}$, and $t \in \mathbb{R}$,
$(D^{t, n, *}_{(K)} X)(t) = (D^{t, n - k, *}_{(K)} P^*_k)(t)$. -/
theorem gfdCaputoOrd_eq_gfdCaputoOrd_genMomPStar {n k : ℕ} (hkn : k ≤ n)
    (K X : ℝ → ℝ) (t : ℝ) :
    gfdCaputoOrd n K X t = gfdCaputoOrd (n - k) K (genMomPStar k X) t := by
  have hfn : iteratedDeriv (n - k) (genMomPStar k X) = iteratedDeriv n X := by
    change iteratedDeriv (n - k) (iteratedDeriv k X) = iteratedDeriv n X
    rw [iteratedDeriv_iteratedDeriv, Nat.sub_add_cancel hkn]
  rw [gfdCaputoOrd_def, gfdCaputoOrd_def, hfn]

/-- If $X \in C^n_{-1}(0, \infty)$ and $k \le n$, then $X^{(k)} \in C^{n - k}_{-1}(0, \infty)$. -/
theorem MemCmNegOne.iteratedDeriv {n k : ℕ} {X : ℝ → ℝ}
    (hkn : k ≤ n) (hX : MemCmNegOne n X) :
    MemCmNegOne (n - k) (iteratedDeriv k X) := by
  refine ⟨?_, ?_, fun j hj ↦ ?_, fun j hj t ht ↦ ?_⟩
  · rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · simpa only [iteratedDeriv_zero] using hX.1
    · rcases eq_or_lt_of_le hkn with rfl | hlt
      · exact hX.2.1
      · exact memCnegOne_of_continuousOn_Ici (hX.2.2.1 k hlt)
  · rw [iteratedDeriv_iteratedDeriv, Nat.sub_add_cancel hkn]
    exact hX.2.1
  · rw [iteratedDeriv_iteratedDeriv]
    exact hX.2.2.1 (j + k) (by omega)
  · rw [iteratedDeriv_iteratedDeriv, iteratedDeriv_iteratedDeriv,
      show j + 1 + k = j + k + 1 by omega]
    exact hX.2.2.2 (j + k) (by omega) t ht

/-- If $X \in C^n_{-1}(0, \infty)$ and $k \le n$, then the generalized momentum $P^*_k = X^{(k)}$
belongs to $C^{n - k}_{-1}(0, \infty)$. -/
theorem MemCmNegOne.genMomPStar {n k : ℕ} {X : ℝ → ℝ}
    (hkn : k ≤ n) (hX : MemCmNegOne n X) :
    MemCmNegOne (n - k) (Papers.arxiv_2510_17806.genMomPStar k X) :=
  hX.iteratedDeriv hkn

/-! ### Initial Taylor Polynomials and Regularity of Luchko Kernels -/

/-- Initial Taylor polynomial $\sum_{j = 0}^{r - 1} c_j\,h_{j + 1}(t)$ in the power-law basis. -/
noncomputable def initPoly (r : ℕ) (init : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range r, init j * powerKernel ((j + 1 : ℕ) : ℝ) t

/-- Definitional unfolding of `initPoly`. -/
lemma initPoly_def (r : ℕ) (init : ℕ → ℝ) (t : ℝ) :
    initPoly r init t = ∑ j ∈ Finset.range r, init j * powerKernel ((j + 1 : ℕ) : ℝ) t := rfl

/-- At order $r = 0$, the initial Taylor polynomial vanishes identically. -/
@[simp, grind =] theorem initPoly_zero (init : ℕ → ℝ) (t : ℝ) :
    initPoly 0 init t = 0 := by
  rw [initPoly_def, Finset.range_zero, Finset.sum_empty]

/-- At order $r = 1$, `initPoly 1 init t` evaluates to `init 0` for $t > 0$. -/
theorem initPoly_one (init : ℕ → ℝ) {t : ℝ} (ht : 0 < t) :
    initPoly 1 init t = init 0 := by
  rw [initPoly_def, Finset.range_one, Finset.sum_singleton, zero_add, Nat.cast_one,
    powerKernel_one ht, mul_one]

/-- When all coefficients vanish, `initPoly` vanishes identically. -/
@[simp, grind =] theorem initPoly_zero_coeffs (r : ℕ) (t : ℝ) :
    initPoly r (fun _ ↦ 0) t = 0 := by simp [initPoly_def]

private lemma contDiff_initPoly_aux (r : ℕ) (init : ℕ → ℝ) :
    ContDiff ℝ ∞ (fun t : ℝ ↦ ∑ j ∈ Finset.range r, init j * (t ^ j / (j.factorial : ℝ))) :=
  ContDiff.sum fun j _ ↦ contDiff_const.mul ((contDiff_id.pow j).div_const _)

/-- On $(0, \infty)$, `initPoly r init` agrees with a polynomial and is smooth ($C^\infty$). -/
theorem contDiffOn_initPoly_Ioi (r : ℕ) (init : ℕ → ℝ) :
    ContDiffOn ℝ ∞ (initPoly r init) (Ioi 0) :=
  (contDiff_initPoly_aux r init).contDiffOn.congr fun t ht ↦ by
    simp_rw [initPoly_def, powerKernel_nat_succ _ (mem_Ioi.mp ht)]

/-- For every $s \in \mathbb{R}$, `initPoly r init` is integrable on $(0, s)$. -/
theorem integrableOn_initPoly_Ioo (r : ℕ) (init : ℕ → ℝ) (s : ℝ) :
    IntegrableOn (initPoly r init) (Ioo 0 s) := by
  refine ((contDiff_initPoly_aux r init).continuous.integrableOn_Icc.mono_set
    Ioo_subset_Icc_self).congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
  simp_rw [initPoly_def, powerKernel_nat_succ _ ht.1]

private lemma hasDerivAt_initPoly_succ (m : ℕ) (init : ℕ → ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (initPoly (m + 1) init) (initPoly m (fun j ↦ init (j + 1)) t) t := by
  let P : ℝ → ℝ := (fun _ ↦ init 0) +
    ∑ j ∈ Finset.range m, fun u ↦ init (j + 1) * (u ^ (j + 1) / ((j + 1).factorial : ℝ))
  have hP : HasDerivAt P (initPoly m (fun j ↦ init (j + 1)) t) t := by
    rw [initPoly_def, ← zero_add (∑ j ∈ Finset.range m, _)]
    refine (hasDerivAt_const t (init 0)).add (HasDerivAt.sum fun j _ ↦ ?_)
    refine (((hasDerivAt_pow (j + 1) t).div_const ((j + 1).factorial : ℝ)).const_mul
      (init (j + 1))).congr_deriv ?_
    have hj1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
    rw [Nat.add_sub_cancel, powerKernel_nat_succ j ht, Nat.factorial_succ, Nat.cast_mul,
      mul_div_mul_left _ _ hj1]
  refine hP.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with u hu
  rw [initPoly_def, Finset.sum_range_succ']
  simp_rw [powerKernel_nat_succ _ (mem_Ioi.mp hu)]
  simp [P, add_comm]

/-- Iterated derivatives of `initPoly` on $(0, \infty)$: for $k \le r$ and $t > 0$,
$\frac{\mathrm{d}^k}{\mathrm{d}t^k}\bigl(\sum_{j = 0}^{r - 1} c_j\,h_{j + 1}(t)\bigr) =
\sum_{j = 0}^{r - k - 1} c_{j + k}\,h_{j + 1}(t)$. -/
theorem iteratedDeriv_initPoly {r k : ℕ} (hkr : k ≤ r) (init : ℕ → ℝ) {t : ℝ} (ht : 0 < t) :
    iteratedDeriv k (initPoly r init) t = initPoly (r - k) (fun j ↦ init (j + k)) t := by
  induction k generalizing r init t with
  | zero => simp only [iteratedDeriv_zero, Nat.sub_zero, add_zero]
  | succ k ih =>
    obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, (Nat.sub_add_cancel (by omega)).symm⟩
    have hev : deriv (initPoly (m + 1) init) =ᶠ[𝓝 t] initPoly m (fun j ↦ init (j + 1)) := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      exact (hasDerivAt_initPoly_succ m init (mem_Ioi.mp hs)).deriv
    rw [iteratedDeriv_succ', hev.iteratedDeriv_eq,
      ih (by omega : k ≤ m) (fun j ↦ init (j + 1)) ht, Nat.succ_sub_succ_eq_sub]
    rfl

/-- Fundamental Theorem of Calculus for Laplace convolution with $h_1 \equiv 1$ on
$C_{-1}(0, \infty)$: for $f \in C_{-1}(0, \infty)$ and $t > 0$,
$\frac{\mathrm{d}}{\mathrm{d}t}(h_1 * f)(t) = f(t)$. -/
theorem hasDerivAt_laplaceConv_powerKernel_one {f : ℝ → ℝ} (hf : MemCnegOne f)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (laplaceConv (powerKernel 1) f) (f t) t := by
  refine (intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable ht.le)
    (hf.continuousOn_Ioi.stronglyMeasurableAtFilter isOpen_Ioi t ht)
    (hf.continuousOn_Ioi.continuousAt (Ioi_mem_nhds ht))).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with u hu
  have hu' : 0 < u := mem_Ioi.mp hu
  rw [laplaceConv_congr_left (fun s hs ↦ powerKernel_one hs.1),
    laplaceConv_eq_intervalIntegral hu'.le]
  simp only [one_mul]

/-- Differentiation lowers the order of `luchkoKernel` on $(0, \infty)$: for $1 \le m$,
$\mu \in C_{-1}(0, \infty)$, and $t > 0$, $\frac{\mathrm{d}}{\mathrm{d}t} M_{m + 1}(t) = M_m(t)$. -/
theorem hasDerivAt_luchkoKernel_succ {m : ℕ} (hm : 1 ≤ m) {μ : ℝ → ℝ} (hμ : MemCnegOne μ)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (luchkoKernel (m + 1) μ) (luchkoKernel m μ t) t := by
  refine (hasDerivAt_laplaceConv_powerKernel_one hμ.luchkoKernel ht).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with u hu
  simpa only [Nat.cast_one] using
    (laplaceConv_powerKernel_luchkoKernel hm le_rfl hμ (mem_Ioi.mp hu)).symm

/-- For $k < n$ and $\mu \in C_{-1}(0, \infty)$, the $n$-th order Luchko kernel
$M_n = \{1\}^{n - 1} * \mu$ is $C^k$ at every $t > 0$. -/
theorem contDiffAt_luchkoKernel {n k : ℕ} (hk : k < n) {μ : ℝ → ℝ} (hμ : MemCnegOne μ)
    {t : ℝ} (ht : 0 < t) :
    ContDiffAt ℝ k (luchkoKernel n μ) t := by
  induction k generalizing n t with
  | zero =>
    rw [Nat.cast_zero]
    exact contDiffAt_zero.mpr ⟨Ioi 0, Ioi_mem_nhds ht, hμ.luchkoKernel.continuousOn_Ioi⟩
  | succ k ih =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel (by omega)).symm⟩
    have hm : 1 ≤ m := by omega
    rw [Nat.cast_add, Nat.cast_one, contDiffAt_succ_iff_hasFDerivAt]
    refine ⟨fun s ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (luchkoKernel m μ s),
      ⟨Ioi 0, Ioi_mem_nhds ht, fun s hs ↦ ?_⟩,
      contDiffAt_const.smulRight (ih (by omega : k < m) ht)⟩
    have hf := (hasDerivAt_luchkoKernel_succ hm hμ (mem_Ioi.mp hs)).hasFDerivAt
    have heq : ContinuousLinearMap.toSpanSingleton ℝ (luchkoKernel m μ s) =
        ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (luchkoKernel m μ s) := by ext; simp
    rwa [heq] at hf

/-- Iterated derivatives of `luchkoKernel` on $(0, \infty)$: for $k < n$,
$\mu \in C_{-1}(0, \infty)$, and $t > 0$, $\frac{\mathrm{d}^k}{\mathrm{d}t^k} M_n(t) =
M_{n - k}(t)$. -/
theorem iteratedDeriv_luchkoKernel {n k : ℕ} (hk : k < n) {μ : ℝ → ℝ} (hμ : MemCnegOne μ)
    {t : ℝ} (ht : 0 < t) :
    iteratedDeriv k (luchkoKernel n μ) t = luchkoKernel (n - k) μ t := by
  induction k generalizing n t with
  | zero => rw [iteratedDeriv_zero, Nat.sub_zero]
  | succ k ih =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel (by omega)).symm⟩
    have hm : 1 ≤ m := by omega
    have hev : deriv (luchkoKernel (m + 1) μ) =ᶠ[𝓝 t] luchkoKernel m μ := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      exact (hasDerivAt_luchkoKernel_succ hm hμ (mem_Ioi.mp hs)).deriv
    rw [iteratedDeriv_succ', hev.iteratedDeriv_eq, ih (by omega : k < m) ht,
      Nat.succ_sub_succ_eq_sub]

end Papers.arxiv_2510_17806
