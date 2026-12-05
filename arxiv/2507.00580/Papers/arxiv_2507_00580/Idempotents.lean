module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Parvathi, A. Tamilselvi, D. Hepsi,
   "Study of $p$-Young tableaux, Robinson-Schensted correspondence and the lacunary Cauchy
   identity of group algebras $KG_{r}$ and $KSG_{r}$", arXiv:2507.00580,
   https://arxiv.org/abs/2507.00580. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2507_00580/README.md.
-/

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Data.ZMod.Units
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Papers.arxiv_2507_00580.HookStrata

/-!
# Character Idempotents and Remark 1 Hook-Stratum Bijections for $KG_r$ and $KSG_r$

This module defines the cyclic character idempotents $E^{(r, s)}_{\rho^i}$,
$\mathbb{E}^{(r, s)}_{\rho^i}$, $T^{(r, s)}_l$, and $T^{(r)}_l$ in the group algebras $KG_r$
and $KSG_r$ (`Paper2rsl.tex`, lines 98–103), establishes their range re-indexing, multiplication,
orthogonality, and mod-$p^s$ unit projection identities, and constructs the Remark 1 bijections
indexing $V^r_s$, $W^r_s$, and $V^r_0$ by idempotent indices.

## Main declarations

- `Papers.arxiv_2507_00580.idempotentE`, `Papers.arxiv_2507_00580.idempotentESG`:
  character idempotents $E^{(r, s)}_{\rho^i}$ and $\mathbb{E}^{(r, s)}_{\rho^i}$.
- `Papers.arxiv_2507_00580.idempotentT`, `Papers.arxiv_2507_00580.idempotentTSG`,
  `Papers.arxiv_2507_00580.idempotentT0`, `Papers.arxiv_2507_00580.idempotentT0SG`:
  $\tau$-character idempotents $T^{(r, s)}_l$ and $T^{(r)}_l$ in $KG_r$ and $KSG_r$.
- `Papers.arxiv_2507_00580.cyclicCharAvg`: character-projection average over $\langle h \rangle$.
- `Papers.arxiv_2507_00580.stratumVsBlockEquiv`, `Papers.arxiv_2507_00580.stratumWsBlockEquiv`,
  `Papers.arxiv_2507_00580.stratumV0IndexEquiv`: Remark 1 hook-partition bijections.
-/

public section

namespace Papers.arxiv_2507_00580

/-! ### Part 1: Character Idempotents in $KG_r$ and $KSG_r$ -/

/-- Character idempotent $E^{(r, s)}_{\rho^i} = \frac{1}{p^r} \sum_{j = 1}^{p^r} \rho^{i j} g^j$
in `MonoidAlgebra K (GroupGr p r)`. -/
noncomputable def idempotentE {K : Type*} [Field K] (p r : ℕ) (ρ : K) (i : ℕ) :
    MonoidAlgebra K (GroupGr p r) :=
  (p ^ r : K)⁻¹ • ∑ j ∈ Finset.Icc 1 (p ^ r),
    (ρ ^ (i * j)) • MonoidAlgebra.single (genG p r ^ j) (1 : K)

theorem idempotentE_def {K : Type*} [Field K] (p r : ℕ) (ρ : K) (i : ℕ) :
    idempotentE p r ρ i = (p ^ r : K)⁻¹ • ∑ j ∈ Finset.Icc 1 (p ^ r),
      (ρ ^ (i * j)) • MonoidAlgebra.single (genG p r ^ j) (1 : K) := by rfl

/-- Character idempotent
$\mathbb{E}^{(r, s)}_{\rho^i} = \frac{1}{p^{r - 1}} \sum_{j = 1}^{p^{r - 1}} \rho^{i j} (g^p)^j$
in `MonoidAlgebra K (GroupSGr p r)`. -/
noncomputable def idempotentESG {K : Type*} [Field K] (p r : ℕ) (ρ : K) (i : ℕ) :
    MonoidAlgebra K (GroupSGr p r) :=
  (p ^ (r - 1) : K)⁻¹ • ∑ j ∈ Finset.Icc 1 (p ^ (r - 1)),
    (ρ ^ (i * j)) • MonoidAlgebra.single (genGp p r ^ j) (1 : K)

theorem idempotentESG_def {K : Type*} [Field K] (p r : ℕ) (ρ : K) (i : ℕ) :
    idempotentESG p r ρ i = (p ^ (r - 1) : K)⁻¹ • ∑ j ∈ Finset.Icc 1 (p ^ (r - 1)),
      (ρ ^ (i * j)) • MonoidAlgebra.single (genGp p r ^ j) (1 : K) := by rfl

/-- Stratum character idempotent
$T^{(r, s)}_l = \frac{1}{p^{r - s}} \sum_{j = 1}^{p^{r - s}} \beta^{l j} \tau^{j p^{s - 1}(p - 1)}$
in `MonoidAlgebra K (GroupGr p r)`. -/
noncomputable def idempotentT {K : Type*} [Field K] (p r s : ℕ) (t : (ZMod (p ^ r))ˣ)
    (β : K) (l : ℕ) : MonoidAlgebra K (GroupGr p r) :=
  (p ^ (r - s) : K)⁻¹ • ∑ j ∈ Finset.Icc 1 (p ^ (r - s)),
    (β ^ (l * j)) • MonoidAlgebra.single (genTau t ^ (j * (p ^ (s - 1) * (p - 1)))) (1 : K)

theorem idempotentT_def {K : Type*} [Field K] (p r s : ℕ) (t : (ZMod (p ^ r))ˣ)
    (β : K) (l : ℕ) :
    idempotentT p r s t β l = (p ^ (r - s) : K)⁻¹ • ∑ j ∈ Finset.Icc 1 (p ^ (r - s)),
      (β ^ (l * j)) • MonoidAlgebra.single (genTau t ^ (j * (p ^ (s - 1) * (p - 1)))) (1 : K) := by
  rfl

/-- Stratum character idempotent $T^{(r, s)}_l$ in `MonoidAlgebra K (GroupSGr p r)`. -/
noncomputable def idempotentTSG {K : Type*} [Field K] (p r s : ℕ) (t : (ZMod (p ^ r))ˣ)
    (β : K) (l : ℕ) : MonoidAlgebra K (GroupSGr p r) :=
  (p ^ (r - s) : K)⁻¹ • ∑ j ∈ Finset.Icc 1 (p ^ (r - s)),
    (β ^ (l * j)) • MonoidAlgebra.single (genTauSG t ^ (j * (p ^ (s - 1) * (p - 1)))) (1 : K)

theorem idempotentTSG_def {K : Type*} [Field K] (p r s : ℕ) (t : (ZMod (p ^ r))ˣ)
    (β : K) (l : ℕ) :
    idempotentTSG p r s t β l = (p ^ (r - s) : K)⁻¹ • ∑ j ∈ Finset.Icc 1 (p ^ (r - s)),
      (β ^ (l * j)) •
        MonoidAlgebra.single (genTauSG t ^ (j * (p ^ (s - 1) * (p - 1)))) (1 : K) := by rfl

/-- Full $\tau$-character idempotent
$T^{(r)}_l = \frac{1}{p^{r - 1}(p - 1)} \sum_{j = 1}^{p^{r - 1}(p - 1)} \zeta^{l j} \tau^j$
in `MonoidAlgebra K (GroupGr p r)`. -/
noncomputable def idempotentT0 {K : Type*} [Field K] (p r : ℕ) (t : (ZMod (p ^ r))ˣ)
    (ζ : K) (l : ℕ) : MonoidAlgebra K (GroupGr p r) :=
  (unitOrder p r : K)⁻¹ • ∑ j ∈ Finset.Icc 1 (unitOrder p r),
    (ζ ^ (l * j)) • MonoidAlgebra.single (genTau t ^ j) (1 : K)

theorem idempotentT0_def {K : Type*} [Field K] (p r : ℕ) (t : (ZMod (p ^ r))ˣ) (ζ : K) (l : ℕ) :
    idempotentT0 p r t ζ l = (unitOrder p r : K)⁻¹ • ∑ j ∈ Finset.Icc 1 (unitOrder p r),
      (ζ ^ (l * j)) • MonoidAlgebra.single (genTau t ^ j) (1 : K) := by rfl

/-- Full $\tau$-character idempotent $T^{(r)}_l$ in `MonoidAlgebra K (GroupSGr p r)`. -/
noncomputable def idempotentT0SG {K : Type*} [Field K] (p r : ℕ) (t : (ZMod (p ^ r))ˣ)
    (ζ : K) (l : ℕ) : MonoidAlgebra K (GroupSGr p r) :=
  (unitOrder p r : K)⁻¹ • ∑ j ∈ Finset.Icc 1 (unitOrder p r),
    (ζ ^ (l * j)) • MonoidAlgebra.single (genTauSG t ^ j) (1 : K)

theorem idempotentT0SG_def {K : Type*} [Field K] (p r : ℕ) (t : (ZMod (p ^ r))ˣ)
    (ζ : K) (l : ℕ) :
    idempotentT0SG p r t ζ l = (unitOrder p r : K)⁻¹ • ∑ j ∈ Finset.Icc 1 (unitOrder p r),
      (ζ ^ (l * j)) • MonoidAlgebra.single (genTauSG t ^ j) (1 : K) := by rfl

/-! ### Part 2: Cyclic Character Averages and Orthogonality -/

/-- Character average $\frac{1}{N} \sum_{j = 1}^N c^j h^j$ in `MonoidAlgebra K G`. -/
noncomputable def cyclicCharAvg {K G : Type*} [Field K] [Group G]
    (N : ℕ) (h : G) (c : K) : MonoidAlgebra K G :=
  (N : K)⁻¹ • ∑ j ∈ Finset.Icc 1 N, (c ^ j) • MonoidAlgebra.single (h ^ j) (1 : K)

theorem cyclicCharAvg_def {K G : Type*} [Field K] [Group G] (N : ℕ) (h : G) (c : K) :
    cyclicCharAvg N h c =
      (N : K)⁻¹ • ∑ j ∈ Finset.Icc 1 N, (c ^ j) • MonoidAlgebra.single (h ^ j) (1 : K) := by rfl

theorem cyclicCharAvg_eq_sum_range {K G : Type*} [Field K] [Group G]
    {N : ℕ} (hN : 1 ≤ N) {h : G} (hh : h ^ N = 1) {c : K} (hc : c ^ N = 1) :
    cyclicCharAvg N h c =
      (N : K)⁻¹ • ∑ j ∈ Finset.range N, (c ^ j) • MonoidAlgebra.single (h ^ j) (1 : K) := by
  rw [cyclicCharAvg_def]; congr 1
  rw [show Finset.Icc 1 N = Finset.Ico 1 (N + 1) from rfl, Finset.sum_Ico_succ_top hN,
    ← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < N)]
  simp [hh, hc, add_comm]

private theorem pow_eq_pow_of_mod_eq {M : Type*} [Monoid M] {x : M} {N : ℕ}
    (hx : x ^ N = 1) {a b : ℕ} (hab : a % N = b % N) : x ^ a = x ^ b := by
  rw [← Nat.div_add_mod a N, ← Nat.div_add_mod b N, hab]; simp [pow_add, pow_mul, hx]

private theorem single_zpow_mul_single_zpow {K G : Type*} [Field K] [Group G] (h : G) (a b : ℤ) :
    MonoidAlgebra.single (h ^ a) (1 : K) * MonoidAlgebra.single (h ^ b) (1 : K) =
      MonoidAlgebra.single (h ^ (a + b)) (1 : K) := by
  rw [MonoidAlgebra.single_mul_single, one_mul, ← zpow_add]

private theorem single_pow_mul_cyclicCharAvg {K G : Type*} [Field K] [Group G]
    {N : ℕ} (hN : 1 ≤ N) {h : G} (hh : h ^ N = 1) {c : K} (hc : c ^ N = 1) (k : ℕ) :
    MonoidAlgebra.single (h ^ k) (1 : K) * cyclicCharAvg N h c =
      (c⁻¹ ^ k) • cyclicCharAvg N h c := by
  have hc0 : c ≠ 0 := fun h0 ↦ by rw [h0, zero_pow (by omega)] at hc; exact zero_ne_one hc
  rw [cyclicCharAvg_eq_sum_range hN hh hc, mul_smul_comm, smul_comm (c⁻¹ ^ k)]
  refine congrArg (fun x : MonoidAlgebra K G ↦ (N : K)⁻¹ • x) ?_
  rw [Finset.mul_sum, Finset.smul_sum]
  have hshift : ∀ a < N, ((k + a) % N + (N - k % N)) % N = a := fun a ha ↦ by
    have hklt : k % N ≤ N := le_of_lt (Nat.mod_lt k (by omega))
    have hdiv : N * (k / N) + k % N = k := Nat.div_add_mod k N
    have hsum : k + a + (N - k % N) = N * (k / N + 1) + a := by zify [hklt]; linarith
    rw [Nat.mod_add_mod, hsum, Nat.mul_add_mod, Nat.mod_eq_of_lt ha]
  refine Finset.sum_bij (fun j _ ↦ (k + j) % N)
    (fun j _ ↦ Finset.mem_range.mpr (Nat.mod_lt _ (by omega)))
    (fun j₁ hj₁ j₂ hj₂ hmod ↦ by
      rw [Finset.mem_range] at hj₁ hj₂
      rw [← hshift j₁ hj₁, ← hshift j₂ hj₂, hmod])
    (fun m hm ↦ by
      rw [Finset.mem_range] at hm
      refine ⟨(m + (N - k % N)) % N, Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), ?_⟩
      have hklt : k % N ≤ N := le_of_lt (Nat.mod_lt k (by omega))
      have hdiv : N * (k / N) + k % N = k := Nat.div_add_mod k N
      have hsum : k + (m + (N - k % N)) = N * (k / N + 1) + m := by zify [hklt]; linarith
      rw [Nat.add_mod_mod, hsum, Nat.mul_add_mod, Nat.mod_eq_of_lt hm])
    (fun j _ ↦ by
      rw [mul_smul_comm, MonoidAlgebra.single_mul_single, one_mul, ← pow_add, smul_smul,
        pow_eq_pow_of_mod_eq hh (Nat.mod_mod _ _).symm]
      have hc_eq : c ^ j = c⁻¹ ^ k * c ^ ((k + j) % N) := by
        rw [← pow_eq_pow_of_mod_eq hc (Nat.mod_mod _ _).symm, pow_add, inv_pow,
          inv_mul_cancel_left₀ (pow_ne_zero k hc0)]
      rw [← hc_eq])

theorem cyclicCharAvg_mul_eq_self {K G : Type*} [Field K] [CharZero K] [Group G]
    {N : ℕ} (hN : 1 ≤ N) {h : G} (hh : h ^ N = 1) {c : K} (hc : c ^ N = 1) :
    cyclicCharAvg N h c * cyclicCharAvg N h c = cyclicCharAvg N h c := by
  have hc0 : c ≠ 0 := fun h0 ↦ by rw [h0, zero_pow (by omega)] at hc; exact zero_ne_one hc
  have hterm : ∀ k ∈ Finset.range N,
      ((c ^ k) • MonoidAlgebra.single (h ^ k) (1 : K)) * cyclicCharAvg N h c =
        (1 : K) • cyclicCharAvg N h c := fun k _ ↦ by
    rw [smul_mul_assoc, single_pow_mul_cyclicCharAvg hN hh hc k, smul_smul, ← mul_pow,
      mul_inv_cancel₀ hc0, one_pow]
  calc
    cyclicCharAvg N h c * cyclicCharAvg N h c
      = (N : K)⁻¹ • ∑ k ∈ Finset.range N,
          (((c ^ k) • MonoidAlgebra.single (h ^ k) (1 : K)) * cyclicCharAvg N h c) := by
        nth_rw 1 [cyclicCharAvg_eq_sum_range hN hh hc]
        rw [smul_mul_assoc, Finset.sum_mul]
    _ = ((N : K)⁻¹ * (N : K)) • cyclicCharAvg N h c := by
        rw [Finset.sum_congr rfl hterm, ← Finset.sum_smul, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul, mul_one, smul_smul]
    _ = cyclicCharAvg N h c := by rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), one_smul]

theorem cyclicCharAvg_mul_eq_zero_of_ne {K G : Type*} [Field K] [Group G]
    {N : ℕ} (hN : 1 ≤ N) {h : G} (hh : h ^ N = 1)
    {c₁ c₂ : K} (hc₁ : c₁ ^ N = 1) (hc₂ : c₂ ^ N = 1) (hne : c₁ ≠ c₂) :
    cyclicCharAvg N h c₁ * cyclicCharAvg N h c₂ = 0 := by
  have hterm : ∀ k ∈ Finset.range N,
      ((c₁ ^ k) • MonoidAlgebra.single (h ^ k) (1 : K)) * cyclicCharAvg N h c₂ =
        ((c₁ * c₂⁻¹) ^ k) • cyclicCharAvg N h c₂ := fun k _ ↦ by
    rw [smul_mul_assoc, single_pow_mul_cyclicCharAvg hN hh hc₂ k, smul_smul, mul_pow]
  have hpow1 : (c₁ * c₂⁻¹) ^ N = 1 := by rw [mul_pow, inv_pow, hc₁, hc₂, inv_one, mul_one]
  have hsum0 : ∑ k ∈ Finset.range N, (c₁ * c₂⁻¹) ^ k = 0 :=
    (mul_eq_zero.mp (by rw [geom_sum_mul, hpow1, sub_self])).resolve_right
      (sub_ne_zero.mpr fun h1 ↦ hne (eq_of_mul_inv_eq_one h1))
  calc
    cyclicCharAvg N h c₁ * cyclicCharAvg N h c₂
      = (N : K)⁻¹ • ∑ k ∈ Finset.range N,
          (((c₁ ^ k) • MonoidAlgebra.single (h ^ k) (1 : K)) * cyclicCharAvg N h c₂) := by
        nth_rw 1 [cyclicCharAvg_eq_sum_range hN hh hc₁]
        rw [smul_mul_assoc, Finset.sum_mul]
    _ = ((N : K)⁻¹ * ∑ k ∈ Finset.range N, (c₁ * c₂⁻¹) ^ k) • cyclicCharAvg N h c₂ := by
        rw [Finset.sum_congr rfl hterm, ← Finset.sum_smul, smul_smul]
    _ = 0 := by rw [hsum0, mul_zero, zero_smul]

theorem cyclicCharAvg_mul_ne_zero {K G : Type*} [Field K] [CharZero K] [Group G]
    {N₁ N₂ : ℕ} (hN₁ : 1 ≤ N₁) (hN₂ : 1 ≤ N₂) {h₁ h₂ : G}
    (hh₁ : h₁ ^ N₁ = 1) (hh₂ : h₂ ^ N₂ = 1)
    (hord₁ : ∀ j : ℕ, h₁ ^ j = 1 → N₁ ∣ j) (hord₂ : ∀ j : ℕ, h₂ ^ j = 1 → N₂ ∣ j)
    (hdisj : ∀ a b : ℕ, h₁ ^ a * h₂ ^ b = 1 → h₁ ^ a = 1 ∧ h₂ ^ b = 1)
    {c₁ c₂ : K} (hc₁ : c₁ ^ N₁ = 1) (hc₂ : c₂ ^ N₂ = 1) :
    cyclicCharAvg N₁ h₁ c₁ * cyclicCharAvg N₂ h₂ c₂ ≠ 0 := by
  classical
  intro hzero
  rw [cyclicCharAvg_eq_sum_range hN₁ hh₁ hc₁, cyclicCharAvg_eq_sum_range hN₂ hh₂ hc₂,
    smul_mul_smul_comm] at hzero
  have hsc : (N₁ : K)⁻¹ * (N₂ : K)⁻¹ ≠ 0 := mul_ne_zero
    (inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))) (inv_ne_zero (Nat.cast_ne_zero.mpr (by omega)))
  have hsum0 := (smul_eq_zero.mp hzero).resolve_left hsc
  let ev1 : MonoidAlgebra K G →+ K :=
    (Finsupp.applyAddHom (1 : G)).comp MonoidAlgebra.coeffAddEquiv.toAddMonoidHom
  have hev : ∀ (g : G) (r : K), ev1 (MonoidAlgebra.single g r) = if g = 1 then r else 0 := by
    intro g r; change (MonoidAlgebra.single g r).coeff 1 = _; rw [MonoidAlgebra.coeff_single]
    split_ifs with hg
    · exact hg ▸ Finsupp.single_eq_same
    · exact Finsupp.single_eq_of_ne (Ne.symm hg)
  have h0 : ev1 ((∑ a ∈ Finset.range N₁, c₁ ^ a • MonoidAlgebra.single (h₁ ^ a) (1 : K)) *
      ∑ b ∈ Finset.range N₂, c₂ ^ b • MonoidAlgebra.single (h₂ ^ b) (1 : K)) = 0 := by
    rw [hsum0, map_zero]
  rw [Finset.sum_mul, map_sum, ← Nat.Ico_zero_eq_range,
    Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < N₁)] at h0
  have ha0 : ev1 ((c₁ ^ 0 • MonoidAlgebra.single (h₁ ^ 0) (1 : K)) *
      ∑ b ∈ Finset.range N₂, c₂ ^ b • MonoidAlgebra.single (h₂ ^ b) (1 : K)) = 1 := by
    rw [Finset.mul_sum, map_sum, ← Nat.Ico_zero_eq_range,
      Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < N₂)]
    have hb0 : ev1 ((c₁ ^ 0 • MonoidAlgebra.single (h₁ ^ 0) (1 : K)) *
        (c₂ ^ 0 • MonoidAlgebra.single (h₂ ^ 0) (1 : K))) = 1 := by
      rw [smul_mul_smul_comm, MonoidAlgebra.single_mul_single, one_mul,
        MonoidAlgebra.smul_single, hev]; simp
    have hbrest : ∀ b ∈ Finset.Ico 1 N₂,
        ev1 ((c₁ ^ 0 • MonoidAlgebra.single (h₁ ^ 0) (1 : K)) *
          (c₂ ^ b • MonoidAlgebra.single (h₂ ^ b) (1 : K))) = 0 := fun b hb ↦ by
      rw [Finset.mem_Ico] at hb
      have hne : h₂ ^ b ≠ 1 := fun heq ↦ by have := Nat.le_of_dvd (by omega) (hord₂ b heq); omega
      rw [smul_mul_smul_comm, MonoidAlgebra.single_mul_single, one_mul,
        MonoidAlgebra.smul_single, hev]; simp [hne]
    rw [hb0, Finset.sum_eq_zero hbrest, add_zero]
  have harest : ∀ a ∈ Finset.Ico 1 N₁,
      ev1 ((c₁ ^ a • MonoidAlgebra.single (h₁ ^ a) (1 : K)) *
        ∑ b ∈ Finset.range N₂, c₂ ^ b • MonoidAlgebra.single (h₂ ^ b) (1 : K)) = 0 := by
    intro a ha; rw [Finset.mem_Ico] at ha; rw [Finset.mul_sum, map_sum]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    have hne : h₁ ^ a * h₂ ^ b ≠ 1 := fun heq ↦ by
      have := Nat.le_of_dvd (by omega) (hord₁ a (hdisj a b heq).1); omega
    rw [smul_mul_smul_comm, MonoidAlgebra.single_mul_single, one_mul,
      MonoidAlgebra.smul_single, hev]; simp [hne]
  rw [ha0, Finset.sum_eq_zero harest, add_zero] at h0
  exact one_ne_zero h0

theorem single_mul_mul_single_ne_zero {K G : Type*} [Field K] [Group G]
    {x : MonoidAlgebra K G} (hx : x ≠ 0) (u v : G) :
    MonoidAlgebra.single u (1 : K) * x * MonoidAlgebra.single v (1 : K) ≠ 0 := fun h0 ↦ hx <| by
  have h1 : MonoidAlgebra.single u⁻¹ (1 : K) * MonoidAlgebra.single u (1 : K) = 1 := by
    rw [MonoidAlgebra.single_mul_single, inv_mul_cancel, one_mul, MonoidAlgebra.one_def]
  have h2 : MonoidAlgebra.single v (1 : K) * MonoidAlgebra.single v⁻¹ (1 : K) = 1 := by
    rw [MonoidAlgebra.single_mul_single, mul_inv_cancel, one_mul, MonoidAlgebra.one_def]
  calc
    x = (MonoidAlgebra.single u⁻¹ (1 : K) * MonoidAlgebra.single u (1 : K)) * x *
          (MonoidAlgebra.single v (1 : K) * MonoidAlgebra.single v⁻¹ (1 : K)) := by
        rw [h1, h2, one_mul, mul_one]
    _ = MonoidAlgebra.single u⁻¹ (1 : K) *
          (MonoidAlgebra.single u (1 : K) * x * MonoidAlgebra.single v (1 : K)) *
          MonoidAlgebra.single v⁻¹ (1 : K) := by simp only [mul_assoc]
    _ = 0 := by rw [h0, mul_zero, zero_mul]

theorem pow_root_prime_pow_of_le {K : Type*} [Field K] {p s m : ℕ} (hsm : s ≤ m)
    {ρ : K} (hρ : ρ ^ (p ^ s) = 1) : ρ ^ (p ^ m) = 1 := by
  obtain ⟨q, hq⟩ := pow_dvd_pow p hsm; rw [hq, pow_mul, hρ, one_pow]

/-! ### Part 3: Unit-Projection Arithmetic and Generator Orders -/

/-- For an odd prime $p$, $1 \le s \le r$, and generator $t$ of $(\mathbb{Z}/p^r\mathbb{Z})^\times$
of order $\varphi(p^r)$, its mod-$p^s$ projection has exact order
$\varphi(p^s) = p^{s - 1}(p - 1)$. -/
theorem orderOf_unitsMap_prime_pow {p r s : ℕ} (hp : p.Prime) (hs : 1 ≤ s) (hsr : s ≤ r)
    {t : (ZMod (p ^ r))ˣ} (ht : orderOf t = unitOrder p r) :
    orderOf (ZMod.unitsMap (pow_dvd_pow p hsr) t) = unitOrder p s := by
  have hr : 1 ≤ r := le_trans hs hsr
  have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  have : NeZero (p ^ s) := ⟨pow_ne_zero s hp.ne_zero⟩
  have htop : Subgroup.zpowers (ZMod.unitsMap (pow_dvd_pow p hsr) t) = ⊤ := by
    rw [Subgroup.eq_top_iff']; intro u
    obtain ⟨v, rfl⟩ := ZMod.unitsMap_surjective (pow_dvd_pow p hsr) u
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp (mem_zpowers_of_orderOf_eq_unitOrder hp hr ht v)
    exact Subgroup.mem_zpowers_iff.mpr ⟨k, (map_zpow _ t k).symm⟩
  rw [← Nat.card_zpowers, htop, Subgroup.card_top, card_units_zmod_prime_pow hp hs]

theorem unitsMap_val_eq_natCast_val {p r s : ℕ} (hp : p.Prime) (hsr : s ≤ r)
    (u : (ZMod (p ^ r))ˣ) :
    ((ZMod.unitsMap (pow_dvd_pow p hsr) u : (ZMod (p ^ s))ˣ) : ZMod (p ^ s)) =
      (((u : ZMod (p ^ r)).val : ℕ) : ZMod (p ^ s)) := by
  have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  rw [ZMod.unitsMap_def, Units.coe_map]
  change ZMod.castHom (pow_dvd_pow p hsr) (ZMod (p ^ s)) (u : ZMod (p ^ r)) = _
  conv_lhs => rw [← ZMod.natCast_zmod_val (u : ZMod (p ^ r))]
  exact map_natCast _ _

theorem unitsMap_pow_stratum_eq_one {p r s : ℕ} (hp : p.Prime) (hs : 1 ≤ s)
    (hsr : s ≤ r) (t : (ZMod (p ^ r))ˣ) :
    ZMod.unitsMap (pow_dvd_pow p hsr) (t ^ (p ^ (s - 1) * (p - 1))) = 1 := by
  have : NeZero (p ^ s) := ⟨pow_ne_zero s hp.ne_zero⟩
  have hcard : Fintype.card (ZMod (p ^ s))ˣ = p ^ (s - 1) * (p - 1) := by
    rw [← Nat.card_eq_fintype_card, card_units_zmod_prime_pow hp hs, unitOrder_def]
  rw [map_pow, ← hcard, pow_card_eq_one]

theorem pow_val_units_eq_of_unitsMap_eq_one {K : Type*} [Field K] {p r s : ℕ}
    (hp : p.Prime) (hsr : s ≤ r) {u : (ZMod (p ^ r))ˣ}
    (hu : ZMod.unitsMap (pow_dvd_pow p hsr) u = 1) {ρ : K} (hρ : ρ ^ (p ^ s) = 1) (i : ℕ) :
    ρ ^ (i * (u : ZMod (p ^ r)).val) = ρ ^ i := by
  have : NeZero (p ^ s) := ⟨pow_ne_zero s hp.ne_zero⟩
  have hcast : (((u : ZMod (p ^ r)).val : ℕ) : ZMod (p ^ s)) = (1 : ℕ) := by
    rw [← unitsMap_val_eq_natCast_val hp hsr u, hu]; simp
  have hmod := (ZMod.natCast_eq_natCast_iff _ 1 (p ^ s)).mp hcast
  have hc : (ρ ^ i) ^ (p ^ s) = 1 := by rw [← pow_mul, mul_comm, pow_mul, hρ, one_pow]
  rw [pow_mul, pow_eq_pow_of_mod_eq hc hmod, pow_one]

theorem coprime_val_units_prime_pow {p r s : ℕ} (hp : p.Prime) (hr : 1 ≤ r)
    (u : (ZMod (p ^ r))ˣ) : Nat.Coprime (u : ZMod (p ^ r)).val (p ^ s) := by
  have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  exact ((ZMod.val_coe_unit_coprime u).coprime_dvd_right (dvd_pow_self p (by omega))).pow_right s

theorem root_pow_ne_of_ne_stratum {K : Type*} [Field K] {p s₁ s₂ a b : ℕ}
    (hp : p.Prime) (hs_ne : s₁ ≠ s₂) {ρ₁ ρ₂ : K}
    (hρ₁ : IsPrimitiveRoot ρ₁ (p ^ s₁)) (hρ₂ : IsPrimitiveRoot ρ₂ (p ^ s₂))
    (ha : Nat.Coprime a (p ^ s₁)) (hb : Nat.Coprime b (p ^ s₂)) : ρ₁ ^ a ≠ ρ₂ ^ b := fun heq ↦ by
  have hp₁ := hρ₁.pow_of_coprime a ha; rw [heq] at hp₁
  exact hs_ne (Nat.pow_right_injective hp.two_le (hp₁.unique (hρ₂.pow_of_coprime b hb)))

theorem root_pow_val_zpow_eq_self_iff {K : Type*} [Field K] {p r s : ℕ}
    (hp : p.Prime) (hs : 1 ≤ s) (hsr : s ≤ r) {t : (ZMod (p ^ r))ˣ}
    (ht : orderOf t = unitOrder p r) {ρ : K} (hρ : IsPrimitiveRoot ρ (p ^ s)) (z : ℤ) :
    ρ ^ ((t ^ z : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)).val = ρ ↔ (unitOrder p s : ℤ) ∣ z := by
  have : NeZero (p ^ s) := ⟨pow_ne_zero s hp.ne_zero⟩
  let ts := ZMod.unitsMap (pow_dvd_pow p hsr) t
  have hord : orderOf ts = unitOrder p s := orderOf_unitsMap_prime_pow hp hs hsr ht
  constructor
  · intro heq
    have h1lt : 1 < p ^ s := one_lt_pow₀ hp.one_lt (by omega)
    have hval_mod : ((t ^ z : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)).val % (p ^ s) = 1 :=
      hρ.pow_inj (Nat.mod_lt _ (pow_pos hp.pos s)) h1lt <| by
        rw [pow_eq_pow_of_mod_eq hρ.pow_eq_one (Nat.mod_mod _ _), heq, pow_one]
    have hts1 : ts ^ z = 1 := Units.ext <| by
      rw [← map_zpow, unitsMap_val_eq_natCast_val hp hsr (t ^ z)]
      have hmodeq : Nat.ModEq (p ^ s) ((t ^ z : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)).val 1 := by
        rw [Nat.ModEq, hval_mod, Nat.mod_eq_of_lt h1lt]
      simpa using (ZMod.natCast_eq_natCast_iff _ 1 (p ^ s)).mpr hmodeq
    rw [← hord]; exact orderOf_dvd_iff_zpow_eq_one.mpr hts1
  · intro hdvd
    rw [← hord] at hdvd
    have hts1 : ZMod.unitsMap (pow_dvd_pow p hsr) (t ^ z) = 1 := by
      rw [map_zpow]; exact orderOf_dvd_iff_zpow_eq_one.mp hdvd
    simpa using pow_val_units_eq_of_unitsMap_eq_one hp hsr hts1 hρ.pow_eq_one 1

theorem genG_pow_eq_one_iff (p r j : ℕ) : genG p r ^ j = 1 ↔ p ^ r ∣ j := by
  rw [genG_pow]
  exact ⟨fun h ↦ (ZMod.natCast_eq_zero_iff j (p ^ r)).mp
    (Multiplicative.ofAdd.injective (congrArg SemidirectProduct.left h)),
    fun hdvd ↦ by simp [(ZMod.natCast_eq_zero_iff j (p ^ r)).mpr hdvd]⟩

theorem genGp_pow_eq_one_iff {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r) (j : ℕ) :
    genGp p r ^ j = 1 ↔ p ^ (r - 1) ∣ j := by
  have hpow : p ^ r = p * p ^ (r - 1) := by conv_lhs => rw [← Nat.sub_add_cancel hr, pow_succ']
  rw [← Subtype.coe_inj, Subgroup.coe_pow, coe_genGp, Subgroup.coe_one, ← pow_mul,
    genG_pow_eq_one_iff, hpow]
  exact Nat.mul_dvd_mul_iff_left hp.pos

theorem genTau_pow_eq_one_iff {p r : ℕ} {t : (ZMod (p ^ r))ˣ}
    (ht : orderOf t = unitOrder p r) (j : ℕ) : genTau t ^ j = 1 ↔ unitOrder p r ∣ j := by
  rw [genTau_pow, ← ht]
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [inv_pow, orderOf_dvd_iff_pow_eq_one.mp h]⟩
  have hr1 : t⁻¹ ^ j = 1 := congrArg SemidirectProduct.right h
  rw [inv_pow, inv_eq_one] at hr1; exact orderOf_dvd_iff_pow_eq_one.mpr hr1

theorem genTau_pow_mul_genG_pow_eq_one {p r : ℕ} (t : (ZMod (p ^ r))ˣ) (a b : ℕ)
    (h : genTau t ^ a * genG p r ^ b = 1) : genTau t ^ a = 1 ∧ genG p r ^ b = 1 := by
  have hright : (genTau t ^ a * genG p r ^ b).right = 1 := congrArg SemidirectProduct.right h
  rw [SemidirectProduct.mul_right, genG_pow, SemidirectProduct.right_inl, mul_one] at hright
  have ha : genTau t ^ a = 1 :=
    SemidirectProduct.ext (by rw [genTau_pow, SemidirectProduct.left_inr]; rfl) hright
  rw [ha, one_mul] at h; exact ⟨ha, h⟩

theorem genTau_zpow_conj_genG_pow_val {p r : ℕ} (hp : p.Prime)
    (t : (ZMod (p ^ r))ˣ) (z : ℤ) (j : ℕ) :
    genTau t ^ (-z) * genG p r ^ j * genTau t ^ z =
      genG p r ^ (((t ^ z : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)).val * j) := by
  have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  rw [genTau_zpow_conj_genG_pow, genG_pow]; congr 2; push_cast; rw [ZMod.natCast_zmod_val]

theorem idempotentE_eq_avg {K : Type*} [Field K] (p r : ℕ) (ρ : K) (i : ℕ) :
    idempotentE p r ρ i = cyclicCharAvg (p ^ r) (genG p r) (ρ ^ i) := by
  simp [idempotentE_def, cyclicCharAvg_def, pow_mul]

theorem idempotentESG_eq_avg {K : Type*} [Field K] (p r : ℕ) (ρ : K) (i : ℕ) :
    idempotentESG p r ρ i = cyclicCharAvg (p ^ (r - 1)) (genGp p r) (ρ ^ i) := by
  simp [idempotentESG_def, cyclicCharAvg_def, pow_mul]

theorem idempotentT_eq_avg {K : Type*} [Field K] (p r s : ℕ) (t : (ZMod (p ^ r))ˣ)
    (β : K) (l : ℕ) :
    idempotentT p r s t β l =
      cyclicCharAvg (p ^ (r - s)) (genTau t ^ (p ^ (s - 1) * (p - 1))) (β ^ l) := by
  simp [idempotentT_def, cyclicCharAvg_def, pow_mul, mul_comm _ (p ^ (s - 1) * (p - 1))]

theorem idempotentTSG_eq_avg {K : Type*} [Field K] (p r s : ℕ) (t : (ZMod (p ^ r))ˣ)
    (β : K) (l : ℕ) :
    idempotentTSG p r s t β l =
      cyclicCharAvg (p ^ (r - s)) (genTauSG t ^ (p ^ (s - 1) * (p - 1))) (β ^ l) := by
  simp [idempotentTSG_def, cyclicCharAvg_def, pow_mul, mul_comm _ (p ^ (s - 1) * (p - 1))]

theorem idempotentT0_eq_avg {K : Type*} [Field K] (p r : ℕ) (t : (ZMod (p ^ r))ˣ)
    (ζ : K) (l : ℕ) :
    idempotentT0 p r t ζ l = cyclicCharAvg (unitOrder p r) (genTau t) (ζ ^ l) := by
  simp [idempotentT0_def, cyclicCharAvg_def, pow_mul]

theorem idempotentT0SG_eq_avg {K : Type*} [Field K] (p r : ℕ) (t : (ZMod (p ^ r))ˣ)
    (ζ : K) (l : ℕ) :
    idempotentT0SG p r t ζ l = cyclicCharAvg (unitOrder p r) (genTauSG t) (ζ ^ l) := by
  simp [idempotentT0SG_def, cyclicCharAvg_def, pow_mul]

/-! ### Part 4: Range Re-Indexing and Orthogonality of Character Idempotents -/

/-- Range re-indexing of $E^{(r, s)}_{\rho^i}$ over `Finset.range (p ^ r)`. -/
theorem idempotentE_eq_sum_range {K : Type*} [Field K] {p r : ℕ} (hp : 1 ≤ p)
    {ρ : K} (hρ : ρ ^ (p ^ r) = 1) (i : ℕ) :
    idempotentE p r ρ i = (p ^ r : K)⁻¹ • ∑ j ∈ Finset.range (p ^ r),
      (ρ ^ (i * j)) • MonoidAlgebra.single (genG p r ^ j) (1 : K) := by
  have hc : (ρ ^ i) ^ (p ^ r) = 1 := by rw [← pow_mul, mul_comm, pow_mul, hρ, one_pow]
  rw [idempotentE_eq_avg, cyclicCharAvg_eq_sum_range (Nat.one_le_pow r p hp) (genG_pow_card p r) hc]
  simp [pow_mul]

/-- Range re-indexing of $\mathbb{E}^{(r, s)}_{\rho^i}$ over `Finset.range (p ^ (r - 1))`. -/
theorem idempotentESG_eq_sum_range {K : Type*} [Field K] {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r)
    {ρ : K} (hρ : ρ ^ (p ^ (r - 1)) = 1) (i : ℕ) :
    idempotentESG p r ρ i = (p ^ (r - 1) : K)⁻¹ • ∑ j ∈ Finset.range (p ^ (r - 1)),
      (ρ ^ (i * j)) • MonoidAlgebra.single (genGp p r ^ j) (1 : K) := by
  have hc : (ρ ^ i) ^ (p ^ (r - 1)) = 1 := by rw [← pow_mul, mul_comm, pow_mul, hρ, one_pow]
  rw [idempotentESG_eq_avg, cyclicCharAvg_eq_sum_range (Nat.one_le_pow _ p hp.pos)
    ((genGp_pow_eq_one_iff hp hr _).mpr dvd_rfl) hc]; simp [pow_mul]

/-- Range re-indexing of $T^{(r, s)}_l$ in $KG_r$ over `Finset.range (p ^ (r - s))`. -/
theorem idempotentT_eq_sum_range {K : Type*} [Field K] {p r s : ℕ} (hp : p.Prime)
    (hs : 1 ≤ s) (hsr : s ≤ r) (t : (ZMod (p ^ r))ˣ) {β : K} (hβ : β ^ (p ^ (r - s)) = 1)
    (l : ℕ) :
    idempotentT p r s t β l = (p ^ (r - s) : K)⁻¹ • ∑ j ∈ Finset.range (p ^ (r - s)),
      (β ^ (l * j)) •
        MonoidAlgebra.single (genTau t ^ (j * (p ^ (s - 1) * (p - 1)))) (1 : K) := by
  have hord : (genTau t ^ (p ^ (s - 1) * (p - 1))) ^ (p ^ (r - s)) = 1 := by
    rw [← pow_mul, mul_comm, ← show unitOrder p r = p ^ (r - s) * (p ^ (s - 1) * (p - 1)) by
      rw [unitOrder_def, ← mul_assoc, ← pow_add, show (r - s) + (s - 1) = r - 1 by omega]]
    exact genTau_pow_unitOrder hp (le_trans hs hsr) t
  have hc : (β ^ l) ^ (p ^ (r - s)) = 1 := by rw [← pow_mul, mul_comm, pow_mul, hβ, one_pow]
  rw [idempotentT_eq_avg, cyclicCharAvg_eq_sum_range (Nat.one_le_pow _ p hp.pos) hord hc]
  simp [pow_mul, mul_comm _ (p ^ (s - 1) * (p - 1))]

/-- Range re-indexing of $T^{(r, s)}_l$ in $KSG_r$ over `Finset.range (p ^ (r - s))`. -/
theorem idempotentTSG_eq_sum_range {K : Type*} [Field K] {p r s : ℕ} (hp : p.Prime)
    (hs : 1 ≤ s) (hsr : s ≤ r) (t : (ZMod (p ^ r))ˣ) {β : K} (hβ : β ^ (p ^ (r - s)) = 1)
    (l : ℕ) :
    idempotentTSG p r s t β l = (p ^ (r - s) : K)⁻¹ • ∑ j ∈ Finset.range (p ^ (r - s)),
      (β ^ (l * j)) •
        MonoidAlgebra.single (genTauSG t ^ (j * (p ^ (s - 1) * (p - 1)))) (1 : K) := by
  have hord : (genTauSG t ^ (p ^ (s - 1) * (p - 1))) ^ (p ^ (r - s)) = 1 := by
    apply Subtype.ext; simp only [Subgroup.coe_pow, coe_genTauSG, Subgroup.coe_one]
    rw [← pow_mul, mul_comm, ← show unitOrder p r = p ^ (r - s) * (p ^ (s - 1) * (p - 1)) by
      rw [unitOrder_def, ← mul_assoc, ← pow_add, show (r - s) + (s - 1) = r - 1 by omega]]
    exact genTau_pow_unitOrder hp (le_trans hs hsr) t
  have hc : (β ^ l) ^ (p ^ (r - s)) = 1 := by rw [← pow_mul, mul_comm, pow_mul, hβ, one_pow]
  rw [idempotentTSG_eq_avg, cyclicCharAvg_eq_sum_range (Nat.one_le_pow _ p hp.pos) hord hc]
  simp [pow_mul, mul_comm _ (p ^ (s - 1) * (p - 1))]

/-- Range re-indexing of $T^{(r)}_l$ in $KG_r$ over `Finset.range (unitOrder p r)`. -/
theorem idempotentT0_eq_sum_range {K : Type*} [Field K] {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r)
    (t : (ZMod (p ^ r))ˣ) {ζ : K} (hζ : ζ ^ unitOrder p r = 1) (l : ℕ) :
    idempotentT0 p r t ζ l = (unitOrder p r : K)⁻¹ • ∑ j ∈ Finset.range (unitOrder p r),
      (ζ ^ (l * j)) • MonoidAlgebra.single (genTau t ^ j) (1 : K) := by
  have hpos : 1 ≤ unitOrder p r := by
    rw [unitOrder_def]; exact Nat.mul_pos (pow_pos hp.pos _) (Nat.sub_pos_of_lt hp.one_lt)
  have hc : (ζ ^ l) ^ unitOrder p r = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ, one_pow]
  rw [idempotentT0_eq_avg, cyclicCharAvg_eq_sum_range hpos (genTau_pow_unitOrder hp hr t) hc]
  simp [pow_mul]

/-- Range re-indexing of $T^{(r)}_l$ in $KSG_r$ over `Finset.range (unitOrder p r)`. -/
theorem idempotentT0SG_eq_sum_range {K : Type*} [Field K] {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r)
    (t : (ZMod (p ^ r))ˣ) {ζ : K} (hζ : ζ ^ unitOrder p r = 1) (l : ℕ) :
    idempotentT0SG p r t ζ l = (unitOrder p r : K)⁻¹ • ∑ j ∈ Finset.range (unitOrder p r),
      (ζ ^ (l * j)) • MonoidAlgebra.single (genTauSG t ^ j) (1 : K) := by
  have hpos : 1 ≤ unitOrder p r := by
    rw [unitOrder_def]; exact Nat.mul_pos (pow_pos hp.pos _) (Nat.sub_pos_of_lt hp.one_lt)
  have hord : genTauSG t ^ unitOrder p r = 1 :=
    Subtype.ext (by simpa using genTau_pow_unitOrder hp hr t)
  have hc : (ζ ^ l) ^ unitOrder p r = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ, one_pow]
  rw [idempotentT0SG_eq_avg, cyclicCharAvg_eq_sum_range hpos hord hc]; simp [pow_mul]

/-- Multiplication and orthogonality law for $E^{(r, s)}_{\rho_1^{i_1}}$ and
$E^{(r, s')}_{\rho_2^{i_2}}$. -/
theorem idempotentE_mul_idempotentE {K : Type*} [Field K] [CharZero K] [DecidableEq K] {p r : ℕ}
    (hp : 1 ≤ p) {ρ₁ ρ₂ : K} {i₁ i₂ : ℕ}
    (h₁ : (ρ₁ ^ i₁) ^ (p ^ r) = 1) (h₂ : (ρ₂ ^ i₂) ^ (p ^ r) = 1) :
    idempotentE p r ρ₁ i₁ * idempotentE p r ρ₂ i₂ =
      if ρ₁ ^ i₁ = ρ₂ ^ i₂ then idempotentE p r ρ₁ i₁ else 0 := by
  rw [idempotentE_eq_avg, idempotentE_eq_avg]
  split_ifs with heq
  · rw [heq]; exact cyclicCharAvg_mul_eq_self (Nat.one_le_pow r p hp) (genG_pow_card p r) h₂
  · exact cyclicCharAvg_mul_eq_zero_of_ne (Nat.one_le_pow r p hp) (genG_pow_card p r) h₁ h₂ heq

/-- Multiplication and orthogonality law for $\mathbb{E}^{(r, s)}_{\rho_1^{i_1}}$ and
$\mathbb{E}^{(r, s')}_{\rho_2^{i_2}}$. -/
theorem idempotentESG_mul_idempotentESG {K : Type*} [Field K] [CharZero K] [DecidableEq K]
    {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r) {ρ₁ ρ₂ : K} {i₁ i₂ : ℕ}
    (h₁ : (ρ₁ ^ i₁) ^ (p ^ (r - 1)) = 1) (h₂ : (ρ₂ ^ i₂) ^ (p ^ (r - 1)) = 1) :
    idempotentESG p r ρ₁ i₁ * idempotentESG p r ρ₂ i₂ =
      if ρ₁ ^ i₁ = ρ₂ ^ i₂ then idempotentESG p r ρ₁ i₁ else 0 := by
  have hg := (genGp_pow_eq_one_iff hp hr _).mpr dvd_rfl
  rw [idempotentESG_eq_avg, idempotentESG_eq_avg]
  split_ifs with heq
  · rw [heq]; exact cyclicCharAvg_mul_eq_self (Nat.one_le_pow _ p hp.pos) hg h₂
  · exact cyclicCharAvg_mul_eq_zero_of_ne (Nat.one_le_pow _ p hp.pos) hg h₁ h₂ heq

/-- Multiplication and orthogonality law for $T^{(r, s)}_{l_1}$ and $T^{(r, s)}_{l_2}$ in
$KG_r$. -/
theorem idempotentT_mul_idempotentT {K : Type*} [Field K] [CharZero K] [DecidableEq K]
    {p r s : ℕ} (hp : p.Prime) (hs : 1 ≤ s) (hsr : s ≤ r) (t : (ZMod (p ^ r))ˣ)
    {β₁ β₂ : K} {l₁ l₂ : ℕ}
    (h₁ : (β₁ ^ l₁) ^ (p ^ (r - s)) = 1) (h₂ : (β₂ ^ l₂) ^ (p ^ (r - s)) = 1) :
    idempotentT p r s t β₁ l₁ * idempotentT p r s t β₂ l₂ =
      if β₁ ^ l₁ = β₂ ^ l₂ then idempotentT p r s t β₁ l₁ else 0 := by
  have hord : (genTau t ^ (p ^ (s - 1) * (p - 1))) ^ (p ^ (r - s)) = 1 := by
    rw [← pow_mul, mul_comm, ← show unitOrder p r = p ^ (r - s) * (p ^ (s - 1) * (p - 1)) by
      rw [unitOrder_def, ← mul_assoc, ← pow_add, show (r - s) + (s - 1) = r - 1 by omega]]
    exact genTau_pow_unitOrder hp (le_trans hs hsr) t
  rw [idempotentT_eq_avg, idempotentT_eq_avg]
  split_ifs with heq
  · rw [heq]; exact cyclicCharAvg_mul_eq_self (Nat.one_le_pow _ p hp.pos) hord h₂
  · exact cyclicCharAvg_mul_eq_zero_of_ne (Nat.one_le_pow _ p hp.pos) hord h₁ h₂ heq

/-- Multiplication and orthogonality law for $T^{(r, s)}_{l_1}$ and $T^{(r, s)}_{l_2}$ in
$KSG_r$. -/
theorem idempotentTSG_mul_idempotentTSG {K : Type*} [Field K] [CharZero K] [DecidableEq K]
    {p r s : ℕ} (hp : p.Prime) (hs : 1 ≤ s) (hsr : s ≤ r) (t : (ZMod (p ^ r))ˣ)
    {β₁ β₂ : K} {l₁ l₂ : ℕ}
    (h₁ : (β₁ ^ l₁) ^ (p ^ (r - s)) = 1) (h₂ : (β₂ ^ l₂) ^ (p ^ (r - s)) = 1) :
    idempotentTSG p r s t β₁ l₁ * idempotentTSG p r s t β₂ l₂ =
      if β₁ ^ l₁ = β₂ ^ l₂ then idempotentTSG p r s t β₁ l₁ else 0 := by
  have hord : (genTauSG t ^ (p ^ (s - 1) * (p - 1))) ^ (p ^ (r - s)) = 1 := by
    apply Subtype.ext; simp only [Subgroup.coe_pow, coe_genTauSG, Subgroup.coe_one]
    rw [← pow_mul, mul_comm, ← show unitOrder p r = p ^ (r - s) * (p ^ (s - 1) * (p - 1)) by
      rw [unitOrder_def, ← mul_assoc, ← pow_add, show (r - s) + (s - 1) = r - 1 by omega]]
    exact genTau_pow_unitOrder hp (le_trans hs hsr) t
  rw [idempotentTSG_eq_avg, idempotentTSG_eq_avg]
  split_ifs with heq
  · rw [heq]; exact cyclicCharAvg_mul_eq_self (Nat.one_le_pow _ p hp.pos) hord h₂
  · exact cyclicCharAvg_mul_eq_zero_of_ne (Nat.one_le_pow _ p hp.pos) hord h₁ h₂ heq

/-- Multiplication and orthogonality law for $T^{(r)}_{l_1}$ and $T^{(r)}_{l_2}$ in $KG_r$. -/
theorem idempotentT0_mul_idempotentT0 {K : Type*} [Field K] [CharZero K] [DecidableEq K]
    {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r) (t : (ZMod (p ^ r))ˣ) {ζ₁ ζ₂ : K} {l₁ l₂ : ℕ}
    (h₁ : (ζ₁ ^ l₁) ^ unitOrder p r = 1) (h₂ : (ζ₂ ^ l₂) ^ unitOrder p r = 1) :
    idempotentT0 p r t ζ₁ l₁ * idempotentT0 p r t ζ₂ l₂ =
      if ζ₁ ^ l₁ = ζ₂ ^ l₂ then idempotentT0 p r t ζ₁ l₁ else 0 := by
  have hpos : 1 ≤ unitOrder p r := by
    rw [unitOrder_def]; exact Nat.mul_pos (pow_pos hp.pos _) (Nat.sub_pos_of_lt hp.one_lt)
  rw [idempotentT0_eq_avg, idempotentT0_eq_avg]
  split_ifs with heq
  · rw [heq]; exact cyclicCharAvg_mul_eq_self hpos (genTau_pow_unitOrder hp hr t) h₂
  · exact cyclicCharAvg_mul_eq_zero_of_ne hpos (genTau_pow_unitOrder hp hr t) h₁ h₂ heq

/-- Multiplication and orthogonality law for $T^{(r)}_{l_1}$ and $T^{(r)}_{l_2}$ in $KSG_r$. -/
theorem idempotentT0SG_mul_idempotentT0SG {K : Type*} [Field K] [CharZero K] [DecidableEq K]
    {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r) (t : (ZMod (p ^ r))ˣ) {ζ₁ ζ₂ : K} {l₁ l₂ : ℕ}
    (h₁ : (ζ₁ ^ l₁) ^ unitOrder p r = 1) (h₂ : (ζ₂ ^ l₂) ^ unitOrder p r = 1) :
    idempotentT0SG p r t ζ₁ l₁ * idempotentT0SG p r t ζ₂ l₂ =
      if ζ₁ ^ l₁ = ζ₂ ^ l₂ then idempotentT0SG p r t ζ₁ l₁ else 0 := by
  have hpos : 1 ≤ unitOrder p r := by
    rw [unitOrder_def]; exact Nat.mul_pos (pow_pos hp.pos _) (Nat.sub_pos_of_lt hp.one_lt)
  have hord : genTauSG t ^ unitOrder p r = 1 :=
    Subtype.ext (by simpa using genTau_pow_unitOrder hp hr t)
  rw [idempotentT0SG_eq_avg, idempotentT0SG_eq_avg]
  split_ifs with heq
  · rw [heq]; exact cyclicCharAvg_mul_eq_self hpos hord h₂
  · exact cyclicCharAvg_mul_eq_zero_of_ne hpos hord h₁ h₂ heq

/-! ### Part 5: Remark 1 Hook-Stratum Block Bijections -/

/-- Remark 1 (`\label{rem1}`(1)) bijection between hook partitions in `stratumVs p r s` and the
$p^{r - s}$ idempotent block indices `Fin (p ^ (r - s))` via `legOffsetToIdempotentEquiv`. -/
noncomputable def stratumVsBlockEquiv {p r s : ℕ} (hodd : Odd p) (hp : 3 ≤ p) (hs : 1 ≤ s) :
    {μ : YoungDiagram // μ ∈ stratumVs p r s} ≃ Fin (p ^ (r - s)) :=
  let toDiagram : Fin (p ^ (r - s)) → {μ : YoungDiagram // μ ∈ stratumVs p r s} :=
    fun u ↦ ⟨hookDiagram (sizeVs p r s) (legMinVs p r s + u.1), by
      rw [mem_stratumVs_iff]
      have := legMinVs_add_pow_eq_legMaxVs (r := r) hp hs
      exact ⟨legMinVs p r s + u.1, ⟨Nat.le_add_right _ _, by omega⟩, rfl⟩⟩
  (Equiv.ofBijective toDiagram
    ⟨fun u₁ u₂ h ↦ by
        have := legMinVs_add_pow_eq_legMaxVs (r := r) hp hs
        have := legMaxVs_le_sizeVs (r := r) hp hs
        exact Fin.ext (by
          have := ((hookDiagram_eq_iff (by omega) (by omega)).mp (congrArg Subtype.val h)).2
          omega),
     fun ⟨μ, hμ⟩ ↦ by
        rcases mem_stratumVs_iff.mp hμ with ⟨k', ⟨hlo, hhi⟩, rfl⟩
        have := legMinVs_add_pow_eq_legMaxVs (r := r) hp hs
        exact ⟨⟨k' - legMinVs p r s, by omega⟩,
          Subtype.ext (by dsimp [toDiagram]; rw [Nat.add_sub_cancel' hlo])⟩⟩).symm.trans
    (legOffsetToIdempotentEquiv p (r - s) hodd)

/-- Remark 1 (`\label{rem1}`(2)) bijection between hook partitions in `stratumWs p r s` and the
$p^{r - s}$ idempotent block indices `Fin (p ^ (r - s))` via `legOffsetToIdempotentEquiv`. -/
noncomputable def stratumWsBlockEquiv {p r s : ℕ} (hodd : Odd p) (hp : 3 ≤ p) (hs : 1 ≤ s)
    (hsr : s + 1 ≤ r) : {μ : YoungDiagram // μ ∈ stratumWs p r s} ≃ Fin (p ^ (r - s)) :=
  let toDiagram : Fin (p ^ (r - s)) → {μ : YoungDiagram // μ ∈ stratumWs p r s} :=
    fun u ↦ ⟨hookDiagram (sizeWs p r s) (legMinWs p r s + u.1), by
      rw [mem_stratumWs_iff]
      have := legMinWs_add_pow_eq_legMaxWs hp hs hsr
      exact ⟨legMinWs p r s + u.1, ⟨Nat.le_add_right _ _, by omega⟩, rfl⟩⟩
  (Equiv.ofBijective toDiagram
    ⟨fun u₁ u₂ h ↦ by
        have := legMinWs_add_pow_eq_legMaxWs hp hs hsr
        have := legMaxWs_le_sizeWs (r := r) hp hs
        exact Fin.ext (by
          have := ((hookDiagram_eq_iff (by omega) (by omega)).mp (congrArg Subtype.val h)).2
          omega),
     fun ⟨μ, hμ⟩ ↦ by
        rcases mem_stratumWs_iff.mp hμ with ⟨k', ⟨hlo, hhi⟩, rfl⟩
        have := legMinWs_add_pow_eq_legMaxWs hp hs hsr
        exact ⟨⟨k' - legMinWs p r s, by omega⟩,
          Subtype.ext (by dsimp [toDiagram]; rw [Nat.add_sub_cancel' hlo])⟩⟩).symm.trans
    (legOffsetToIdempotentEquiv p (r - s) hodd)

/-- Remark 1 (`\label{rem1}`(3)) bijection between $1$-dimensional hook partitions in
`stratumV0 p r` ($= W^r_0$) and `Fin (unitOrder p r)`. -/
noncomputable def stratumV0IndexEquiv (p r : ℕ) :
    {μ : YoungDiagram // μ ∈ stratumV0 p r} ≃ Fin (unitOrder p r) :=
  let toDiagram : Fin (unitOrder p r) → {μ : YoungDiagram // μ ∈ stratumV0 p r} :=
    fun l ↦ ⟨hookDiagram (sizeV0 p r) l.1,
      by rw [mem_stratumV0_iff, sizeV0_def]; exact ⟨l.1, l.2, rfl⟩⟩
  (Equiv.ofBijective toDiagram
    ⟨fun l₁ l₂ h ↦ by
        have hv := congrArg Subtype.val h; dsimp [toDiagram] at hv; rw [sizeV0_def] at hv
        exact Fin.ext ((hookDiagram_eq_iff l₁.2 l₂.2).mp hv).2,
     fun ⟨μ, hμ⟩ ↦ by
        rcases mem_stratumV0_iff.mp hμ with ⟨i, hi, rfl⟩; rw [sizeV0_def] at hi
        exact ⟨⟨i, hi⟩, rfl⟩⟩).symm

end Papers.arxiv_2507_00580
