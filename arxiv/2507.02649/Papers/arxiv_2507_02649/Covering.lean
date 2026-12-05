module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sunder Ram Krishnan, "Restricted
   Quasiconvexity Isometry Property for Symmetric $\alpha$-Stable Random Matrices",
   arXiv:2507.02649v1, https://arxiv.org/abs/2507.02649v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_02649.Basic

import Mathlib.Data.Finset.Order
import Mathlib.Data.Finset.Powerset
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Covering Number Bounds for $\ell_\alpha$ Balls and Sparse $\ell_\alpha$ Balls

Formalization of Lemma 2.3 (`lem:covering`) from Sunder Ram Krishnan, *Restricted
Quasiconvexity Isometry Property for Symmetric $\alpha$-Stable Random Matrices*
(`arXiv:2507.02649`, Section 2):

1. The covering constant $C_{\mathrm{net}}(\alpha) = 2 (2^{1/\alpha - 1})^2 + 2^{1/\alpha - 1}$
   (`netConst`) and the internal $\epsilon$-net predicate `IsLpQuasiNet` under the $\ell_\alpha$
   quasi-norm.
2. Volumetric packing and greedy maximal $\epsilon$-separated net construction on the
   $k$-dimensional $\ell_\alpha$ unit ball $\mathbb{B}_\alpha^k$ (`exists_lpBall_net`), yielding
   an internal $\epsilon$-net of cardinality at most $(C_{\mathrm{net}}(\alpha)/\epsilon)^k$.
3. Support decomposition over $\binom{N}{k}$ subsets of size $k$ (`exists_sparseLpBall_net`),
   yielding an internal $\epsilon$-net of the sparse $\ell_\alpha$ unit ball
   $\mathbb{B}_{\alpha,k}^N$ of cardinality at most
   $(C_{\mathrm{net}}(\alpha)/\epsilon)^k \binom{N}{k}$.

## Main declarations

- `Papers.«arxiv-2507.02649».netConst`, `Papers.«arxiv-2507.02649».netConst_def`,
  `Papers.«arxiv-2507.02649».netConst_pos`
- `Papers.«arxiv-2507.02649».IsLpQuasiNet`, `Papers.«arxiv-2507.02649».isLpQuasiNet_def`,
  `Papers.«arxiv-2507.02649».isLpQuasiNet_iff`
- `Papers.«arxiv-2507.02649».exists_lpBall_net`
- `Papers.«arxiv-2507.02649».exists_sparseLpBall_net`

## Source correspondence

- `sample.tex`: Lemma 2.3 (`\label{lem:covering}`, lines 348–425).
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Set
open scoped BigOperators ENNReal Pointwise

namespace Papers.arxiv_2507_02649

/-! ### 1. Covering constant and internal $\ell_\alpha$ $\epsilon$-nets -/

section NetDefs

/-- The covering constant
$C_{\mathrm{net}}(\alpha) = 2 C_\alpha^2 + C_\alpha = 2(2^{1/\alpha - 1})^2 + 2^{1/\alpha - 1}$
from Lemma 2.3 of `arXiv:2507.02649`. -/
def netConst (α : ℝ) : ℝ :=
  2 * (quasiTriangleConst α) ^ 2 + quasiTriangleConst α

/-- Definitional unfolding of `netConst`. -/
lemma netConst_def (α : ℝ) :
    netConst α = 2 * (quasiTriangleConst α) ^ 2 + quasiTriangleConst α := rfl

lemma netConst_pos (α : ℝ) : 0 < netConst α := by
  rw [netConst_def]
  have hC : 0 < quasiTriangleConst α := quasiTriangleConst_pos α
  positivity

/-- An internal $\epsilon$-net `N_net` of a subset `S ⊆ ℝ^J` under the $\ell_\alpha$ quasi-norm:
every point of `N_net` lies in `S`, and every point of `S` lies within $\ell_\alpha$ distance
$\epsilon$ of some point of `N_net`. -/
def IsLpQuasiNet {J : Type*} [Fintype J] (α ε : ℝ) (S : Set (J → ℝ))
    (N_net : Finset (J → ℝ)) : Prop :=
  (∀ y ∈ N_net, y ∈ S) ∧ ∀ x ∈ S, ∃ y ∈ N_net, lpQuasiNorm α (x - y) ≤ ε

/-- Definitional unfolding of `IsLpQuasiNet`. -/
lemma isLpQuasiNet_def {J : Type*} [Fintype J] (α ε : ℝ) (S : Set (J → ℝ))
    (N_net : Finset (J → ℝ)) :
    IsLpQuasiNet α ε S N_net =
      ((∀ y ∈ N_net, y ∈ S) ∧ ∀ x ∈ S, ∃ y ∈ N_net, lpQuasiNorm α (x - y) ≤ ε) := rfl

lemma isLpQuasiNet_iff {J : Type*} [Fintype J] {α ε : ℝ} {S : Set (J → ℝ)}
    {N_net : Finset (J → ℝ)} :
    IsLpQuasiNet α ε S N_net ↔
      (∀ y ∈ N_net, y ∈ S) ∧ ∀ x ∈ S, ∃ y ∈ N_net, lpQuasiNorm α (x - y) ≤ ε := Iff.rfl

end NetDefs

/-! ### 2. Volumetric covering bound for $\mathbb{B}_\alpha^k$ -/

section LpBallCovering

private def openLpBall (α r : ℝ) (k : ℕ) (x : Fin k → ℝ) : Set (Fin k → ℝ) :=
  {y | lpQuasiNorm α (y - x) < r}

private lemma continuous_lpQuasiNorm {α : ℝ} (hα : 0 < α) (k : ℕ) :
    Continuous (lpQuasiNorm α : (Fin k → ℝ) → ℝ) := by
  have hterm : ∀ j : Fin k, Continuous fun x : Fin k → ℝ ↦ |x j| ^ α :=
    fun j ↦ ((continuous_apply j).abs).rpow_const fun _ ↦ Or.inr hα.le
  have h1 : Continuous fun x : Fin k → ℝ ↦ ∑ j : Fin k, |x j| ^ α := by
    induction (Finset.univ : Finset (Fin k)) using Finset.induction_on with
    | empty => simp [continuous_const]
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hterm a).add ih
  exact h1.rpow_const fun _ ↦ Or.inr (one_div_nonneg.mpr hα.le)

private lemma measurableSet_openLpBall {α : ℝ} (hα : 0 < α) (r : ℝ) (k : ℕ)
    (x : Fin k → ℝ) : MeasurableSet (openLpBall α r k x) :=
  (isOpen_lt ((continuous_lpQuasiNorm hα k).comp (continuous_sub_right x))
    continuous_const).measurableSet

private lemma openLpBall_disjoint {α ε : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {k : ℕ} {x y : Fin k → ℝ} (hxy : ε ≤ lpQuasiNorm α (x - y)) :
    Disjoint (openLpBall α (ε / (2 * quasiTriangleConst α)) k x)
      (openLpBall α (ε / (2 * quasiTriangleConst α)) k y) := by
  set C : ℝ := quasiTriangleConst α
  have hC : 0 < C := quasiTriangleConst_pos α
  rw [Set.disjoint_left]
  intro z hzx hzy
  change lpQuasiNorm α (z - x) < ε / (2 * C) at hzx
  change lpQuasiNorm α (z - y) < ε / (2 * C) at hzy
  have hxz : lpQuasiNorm α (x - z) = lpQuasiNorm α (z - x) := by
    rw [← neg_sub z x, lpQuasiNorm_neg]
  have htri : lpQuasiNorm α (x - y) ≤
      C * (lpQuasiNorm α (x - z) + lpQuasiNorm α (z - y)) := by
    have heq : x - y = (x - z) + (z - y) := by abel
    rw [heq]
    exact lpQuasiNorm_add_le hα0 hα1 (x - z) (z - y)
  have hsum : C * (lpQuasiNorm α (x - z) + lpQuasiNorm α (z - y)) < ε := by
    rw [hxz]
    calc C * (lpQuasiNorm α (z - x) + lpQuasiNorm α (z - y))
        < C * (ε / (2 * C) + ε / (2 * C)) :=
          mul_lt_mul_of_pos_left (add_lt_add hzx hzy) hC
      _ = ε := by field_simp [hC.ne']; ring
  linarith

private lemma openLpBall_subset_centered {α ε : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {k : ℕ} {x : Fin k → ℝ} (hx : x ∈ lpBall α 1 k) {y : Fin k → ℝ}
    (hy : y ∈ openLpBall α (ε / (2 * quasiTriangleConst α)) k x) :
    y ∈ openLpBall α (quasiTriangleConst α + ε / 2) k 0 := by
  set C : ℝ := quasiTriangleConst α
  have hC : 0 < C := quasiTriangleConst_pos α
  change lpQuasiNorm α (y - x) < ε / (2 * C) at hy
  change lpQuasiNorm α (y - 0) < C + ε / 2
  rw [sub_zero]
  have htri : lpQuasiNorm α y ≤ C * (lpQuasiNorm α (y - x) + lpQuasiNorm α x) := by
    have heq : y = (y - x) + x := by abel
    conv_lhs => rw [heq]
    exact lpQuasiNorm_add_le hα0 hα1 (y - x) x
  have hx1 : lpQuasiNorm α x ≤ 1 := mem_lpBall_iff.mp hx
  have hlt : C * (lpQuasiNorm α (y - x) + lpQuasiNorm α x) < C + ε / 2 := by
    calc C * (lpQuasiNorm α (y - x) + lpQuasiNorm α x)
        < C * (ε / (2 * C) + 1) :=
          mul_lt_mul_of_pos_left (add_lt_add_of_lt_of_le hy hx1) hC
      _ = C + ε / 2 := by field_simp [hC.ne']; ring
  exact htri.trans_lt hlt

private lemma openLpBall_eq_smul {α r : ℝ} (hα : 0 < α) (hr : 0 < r) (k : ℕ) :
    openLpBall α r k 0 = r • openLpBall α 1 k 0 := by
  ext y
  simp only [openLpBall, sub_zero, Set.mem_ofPred_eq, Set.mem_smul_set]
  constructor
  · intro hy
    refine ⟨r⁻¹ • y, ?_, smul_inv_smul₀ hr.ne' y⟩
    rw [lpQuasiNorm_smul hα, abs_of_pos (inv_pos.mpr hr)]
    calc r⁻¹ * lpQuasiNorm α y < r⁻¹ * r := mul_lt_mul_of_pos_left hy (inv_pos.mpr hr)
      _ = 1 := inv_mul_cancel₀ hr.ne'
  · rintro ⟨z, hz, rfl⟩
    rw [lpQuasiNorm_smul hα, abs_of_pos hr]
    simpa using mul_lt_mul_of_pos_left hz hr

private lemma volume_openLpBall_zero {α r : ℝ} (hα : 0 < α) (hr : 0 < r) (k : ℕ) :
    volume (openLpBall α r k 0) = ENNReal.ofReal (r ^ k) * volume (openLpBall α 1 k 0) := by
  rw [openLpBall_eq_smul hα hr k, Measure.addHaar_smul volume r (openLpBall α 1 k 0),
    Module.finrank_fin_fun ℝ, abs_of_pos (pow_pos hr k)]

private lemma volume_openLpBall {α r : ℝ} (hα : 0 < α) (hr : 0 < r) (k : ℕ)
    (x : Fin k → ℝ) :
    volume (openLpBall α r k x) = ENNReal.ofReal (r ^ k) * volume (openLpBall α 1 k 0) := by
  have heq : openLpBall α r k x = (fun y ↦ -x + y) ⁻¹' openLpBall α r k 0 := by
    ext y
    simp [openLpBall, sub_eq_add_neg, add_comm]
  rw [heq, measure_preimage_add volume (-x) (openLpBall α r k 0),
    volume_openLpBall_zero hα hr k]

private lemma volume_openLpBall_unit_pos {α : ℝ} (hα : 0 < α) {k : ℕ} (hk : 0 < k) :
    0 < volume (openLpBall α 1 k 0) := by
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  set a : ℝ := (2 * (k : ℝ)) ^ (-(1 / α))
  have ha : 0 < a := Real.rpow_pos_of_pos (by positivity) _
  set B : Set (Fin k → ℝ) := Set.pi Set.univ fun _ : Fin k ↦ Set.Ioo (-a) a
  have hsub : B ⊆ openLpBall α 1 k 0 := by
    intro z hz
    change lpQuasiNorm α (z - 0) < 1
    rw [sub_zero, lpQuasiNorm_def]
    have ha_rpow : a ^ α = (2 * (k : ℝ))⁻¹ := by
      dsimp [a]
      rw [← Real.rpow_mul (by positivity)]
      have hexp : -(1 / α) * α = -1 := by field_simp [hα.ne']
      rw [hexp, Real.rpow_neg_one]
    have hsum : ∑ j : Fin k, |z j| ^ α ≤ 1 / 2 := by
      have hterm : ∀ j : Fin k, |z j| ^ α ≤ (2 * (k : ℝ))⁻¹ := by
        intro j
        have hj : |z j| ≤ a := le_of_lt (abs_lt.mpr (hz j (Set.mem_univ j)))
        calc |z j| ^ α ≤ a ^ α := Real.rpow_le_rpow (abs_nonneg _) hj hα.le
          _ = (2 * (k : ℝ))⁻¹ := ha_rpow
      calc ∑ j : Fin k, |z j| ^ α ≤ ∑ _ : Fin k, (2 * (k : ℝ))⁻¹ :=
            Finset.sum_le_sum fun j _ ↦ hterm j
        _ = (k : ℝ) * (2 * (k : ℝ))⁻¹ := by simp
        _ = 1 / 2 := by field_simp [hkpos.ne']
    calc (∑ j : Fin k, |z j| ^ α) ^ (1 / α)
        ≤ (1 / 2 : ℝ) ^ (1 / α) :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) α)
            hsum (one_div_nonneg.mpr hα.le)
      _ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (one_div_pos.mpr hα)
  have hvolB : volume B = (ENNReal.ofReal (2 * a)) ^ k := by
    rw [volume_pi_pi]
    simp [Real.volume_Ioo, sub_neg_eq_add, two_mul]
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [hvolB]
  exact ENNReal.pow_pos (ENNReal.ofReal_pos.mpr (by positivity)) k

private lemma volume_openLpBall_unit_lt_top {α : ℝ} (hα : 0 < α) (k : ℕ) :
    volume (openLpBall α 1 k 0) < ⊤ := by
  set B : Set (Fin k → ℝ) := Set.pi Set.univ fun _ : Fin k ↦ Set.Ioo (-1 : ℝ) 1
  have hsub : openLpBall α 1 k 0 ⊆ B := by
    intro z hz j _
    change lpQuasiNorm α (z - 0) < 1 at hz
    rw [sub_zero] at hz
    exact abs_lt.mp ((abs_apply_le_lpQuasiNorm hα z j).trans_lt hz)
  refine lt_of_le_of_lt (measure_mono hsub) ?_
  rw [volume_pi_pi]
  simp [Real.volume_Ioo, sub_neg_eq_add, ENNReal.pow_lt_top ENNReal.ofReal_lt_top]

private def IsLpSeparated {α ε : ℝ} {k : ℕ} (S : Finset (Fin k → ℝ)) : Prop :=
  (∀ x ∈ S, x ∈ lpBall α 1 k) ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ε ≤ lpQuasiNorm α (x - y)

private lemma card_le_of_isLpSeparated {α ε : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hε0 : 0 < ε) (hε1 : ε < 1) {k : ℕ} (hk : 0 < k) {S : Finset (Fin k → ℝ)}
    (hS : @IsLpSeparated α ε k S) :
    (S.card : ℝ) ≤ (netConst α / ε) ^ k := by
  set C : ℝ := quasiTriangleConst α
  set r : ℝ := ε / (2 * C)
  set R : ℝ := C + ε / 2
  have hC : 0 < C := quasiTriangleConst_pos α
  have hr : 0 < r := by positivity
  have hR : 0 < R := by positivity
  have hdisj : (S : Set (Fin k → ℝ)).PairwiseDisjoint (openLpBall α r k) := by
    intro x hx y hy hxy
    exact openLpBall_disjoint hα0 hα1.le (hS.2 x hx y hy hxy)
  have hunion_sub : (⋃ x ∈ S, openLpBall α r k x) ⊆ openLpBall α R k 0 := by
    intro y hy
    rcases Set.mem_iUnion₂.mp hy with ⟨x, hx, hyx⟩
    exact openLpBall_subset_centered hα0 hα1.le (hS.1 x hx) hyx
  set V₀ : ℝ≥0∞ := volume (openLpBall α 1 k 0)
  have hV₀_ne0 : V₀ ≠ 0 := (volume_openLpBall_unit_pos hα0 hk).ne'
  have hV₀_top : V₀ ≠ ⊤ := (volume_openLpBall_unit_lt_top hα0 k).ne
  have hmeas_union : volume (⋃ x ∈ S, openLpBall α r k x) =
      ENNReal.ofReal ((S.card : ℝ) * r ^ k) * V₀ := by
    rw [measure_biUnion_finset hdisj (fun x _ ↦ measurableSet_openLpBall hα0 r k x)]
    simp only [volume_openLpBall hα0 hr k, Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have hvol_le : ENNReal.ofReal ((S.card : ℝ) * r ^ k) * V₀ ≤ ENNReal.ofReal (R ^ k) * V₀ := by
    rw [← hmeas_union, ← volume_openLpBall_zero hα0 hR k]
    exact measure_mono hunion_sub
  have hV₀_pos : 0 < V₀.toReal := ENNReal.toReal_pos hV₀_ne0 hV₀_top
  have htoReal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hV₀_top) hvol_le
  simp only [ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr.le k)),
    ENNReal.toReal_ofReal (pow_nonneg hR.le k)] at htoReal
  have hrk_le : (S.card : ℝ) * r ^ k ≤ R ^ k := le_of_mul_le_mul_right htoReal hV₀_pos
  have hrk_pos : 0 < r ^ k := pow_pos hr k
  have hcard_le : (S.card : ℝ) ≤ (R / r) ^ k := by
    rw [div_pow, le_div_iff₀ hrk_pos]
    exact hrk_le
  have hRr : R / r ≤ netConst α / ε := by
    have heq : R / r = (2 * C ^ 2 + C * ε) / ε := by
      dsimp [R, r]
      field_simp [hC.ne', hε0.ne']
    rw [heq, netConst_def]
    refine div_le_div_of_nonneg_right ?_ hε0.le
    nlinarith [mul_le_mul_of_nonneg_left hε1.le hC.le]
  exact hcard_le.trans (pow_le_pow_left₀ (div_nonneg hR.le hr.le) hRr k)

private lemma isLpSeparated_or_insert {α ε : ℝ} (hα0 : 0 < α) (hε0 : 0 < ε)
    {k : ℕ} {S : Finset (Fin k → ℝ)} (hS : @IsLpSeparated α ε k S) :
    IsLpQuasiNet α ε (lpBall α 1 k) S ∨
      ∃ x ∉ S, @IsLpSeparated α ε k (insert x S) := by
  by_cases hcov : ∀ x ∈ lpBall α 1 k, ∃ y ∈ S, lpQuasiNorm α (x - y) ≤ ε
  · exact Or.inl ⟨hS.1, hcov⟩
  · push Not at hcov
    rcases hcov with ⟨x, hx, hfar⟩
    have hxS : x ∉ S := fun hxmem ↦ by
      have := hfar x hxmem
      rw [sub_self, lpQuasiNorm_zero hα0.ne'] at this
      linarith
    refine Or.inr ⟨x, hxS, ?_, ?_⟩
    · intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hyS
      · exact hx
      · exact hS.1 y hyS
    · intro u hu v hv huv
      rcases Finset.mem_insert.mp hu with rfl | huS
      · rcases Finset.mem_insert.mp hv with rfl | hvS
        · exact (huv rfl).elim
        · exact (hfar v hvS).le
      · rcases Finset.mem_insert.mp hv with rfl | hvS
        · rw [← neg_sub v u, lpQuasiNorm_neg]
          exact (hfar u huS).le
        · exact hS.2 u huS v hvS huv

private lemma exists_lpBall_net_aux {α ε : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hε0 : 0 < ε) (hε1 : ε < 1) {k : ℕ} (hk : 0 < k) :
    ∀ (m : ℕ) (S : Finset (Fin k → ℝ)),
      @IsLpSeparated α ε k S →
      Nat.floor ((netConst α / ε) ^ k) - S.card ≤ m →
      ∃ N_net : Finset (Fin k → ℝ),
        IsLpQuasiNet α ε (lpBall α 1 k) N_net ∧
        (N_net.card : ℝ) ≤ (netConst α / ε) ^ k := by
  intro m
  induction m with
  | zero =>
    intro S hS hm
    have hcard := card_le_of_isLpSeparated hα0 hα1 hε0 hε1 hk hS
    have hle_floor : S.card ≤ Nat.floor ((netConst α / ε) ^ k) := Nat.le_floor hcard
    rcases isLpSeparated_or_insert hα0 hε0 hS with hnet | ⟨x, hxS, hS'⟩
    · exact ⟨S, hnet, hcard⟩
    · have hle_floor' : (insert x S).card ≤ Nat.floor ((netConst α / ε) ^ k) :=
        Nat.le_floor (card_le_of_isLpSeparated hα0 hα1 hε0 hε1 hk hS')
      rw [Finset.card_insert_of_notMem hxS] at hle_floor'
      omega
  | succ m ih =>
    intro S hS hm
    have hcard := card_le_of_isLpSeparated hα0 hα1 hε0 hε1 hk hS
    have hle_floor : S.card ≤ Nat.floor ((netConst α / ε) ^ k) := Nat.le_floor hcard
    rcases isLpSeparated_or_insert hα0 hε0 hS with hnet | ⟨x, hxS, hS'⟩
    · exact ⟨S, hnet, hcard⟩
    · have hle_floor' : (insert x S).card ≤ Nat.floor ((netConst α / ε) ^ k) :=
        Nat.le_floor (card_le_of_isLpSeparated hα0 hα1 hε0 hε1 hk hS')
      rw [Finset.card_insert_of_notMem hxS] at hle_floor'
      exact ih (insert x S) hS' (by rw [Finset.card_insert_of_notMem hxS]; omega)

/-- Step 1 of Lemma 2.3 (`arXiv:2507.02649`): for $0 < \alpha < 1$, $0 < \epsilon < 1$, and any
$k \in \mathbb{N}$, the $k$-dimensional $\ell_\alpha$ unit ball $\mathbb{B}_\alpha^k$ admits an
internal $\epsilon$-net of cardinality at most $(C_{\mathrm{net}}(\alpha) / \epsilon)^k$. -/
theorem exists_lpBall_net {α ε : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hε0 : 0 < ε) (hε1 : ε < 1) (k : ℕ) :
    ∃ N_net : Finset (Fin k → ℝ),
      IsLpQuasiNet α ε (lpBall α 1 k) N_net ∧
      (N_net.card : ℝ) ≤ (netConst α / ε) ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨{0}, ⟨?_, ?_⟩, by simp⟩
    · intro y hy
      rw [Finset.mem_singleton.mp hy, mem_lpBall_iff, lpQuasiNorm_zero hα0.ne']
      exact zero_le_one
    · intro x _
      refine ⟨0, Finset.mem_singleton_self 0, ?_⟩
      have hx0 : x - 0 = 0 := Subsingleton.elim _ _
      rw [hx0, lpQuasiNorm_zero hα0.ne']
      exact hε0.le
  · exact exists_lpBall_net_aux hα0 hα1 hε0 hε1 hk
      (Nat.floor ((netConst α / ε) ^ k)) ∅
      ⟨fun _ h ↦ (Finset.notMem_empty _ h).elim, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
      (Nat.sub_le _ _)

end LpBallCovering

/-! ### 3. Covering bound for the sparse $\ell_\alpha$ unit ball $\mathbb{B}_{\alpha,k}^N$ -/

section SparseLpBallCovering

private def embedSupport {k N : ℕ} (e : Fin k ↪ Fin N) (u : Fin k → ℝ) : Fin N → ℝ :=
  fun j ↦ if hj : ∃ i, e i = j then u hj.choose else 0

private lemma embedSupport_apply_emb {k N : ℕ} (e : Fin k ↪ Fin N) (u : Fin k → ℝ)
    (i : Fin k) : embedSupport e u (e i) = u i := by
  have hj : ∃ i', e i' = e i := ⟨i, rfl⟩
  simp only [embedSupport, dite_eq_left hj]
  congr 1
  exact e.injective hj.choose_spec

private lemma embedSupport_apply_not_mem {k N : ℕ} (e : Fin k ↪ Fin N) (u : Fin k → ℝ)
    {j : Fin N} (hj : j ∉ Finset.univ.map e) : embedSupport e u j = 0 := by
  have hne : ¬ ∃ i, e i = j := by simpa [Finset.mem_map] using hj
  simp [embedSupport, dite_eq_right_iff.mpr (fun h ↦ (hne h).elim)]

private lemma embedSupport_sub {k N : ℕ} (e : Fin k ↪ Fin N) (u v : Fin k → ℝ) :
    embedSupport e (u - v) = embedSupport e u - embedSupport e v := by
  ext j
  by_cases hj : ∃ i, e i = j <;> simp [embedSupport, hj]

private lemma lpQuasiNorm_embedSupport {α : ℝ} (hα : α ≠ 0) {k N : ℕ}
    (e : Fin k ↪ Fin N) (u : Fin k → ℝ) :
    lpQuasiNorm α (embedSupport e u) = lpQuasiNorm α u := by
  rw [lpQuasiNorm_def, lpQuasiNorm_def]
  congr 1
  have hsum : ∑ j : Fin N, |embedSupport e u j| ^ α =
      ∑ j ∈ Finset.univ.map e, |embedSupport e u j| ^ α := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
    rw [embedSupport_apply_not_mem e u hj, abs_zero, Real.zero_rpow hα]
  rw [hsum, Finset.sum_map]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [embedSupport_apply_emb]

private lemma isSparseVec_embedSupport {k N : ℕ} (e : Fin k ↪ Fin N) (u : Fin k → ℝ) :
    Matrix.IsSparseVec k (embedSupport e u) :=
  ⟨Finset.univ.map e, by simp, fun _ hj ↦ embedSupport_apply_not_mem e u hj⟩

private def netOnSupport {k N : ℕ} (M_ball : Finset (Fin k → ℝ))
    (T : Finset (Fin N)) : Finset (Fin N → ℝ) :=
  if hT : T.card = k then
    M_ball.image (embedSupport (T.orderEmbOfFin hT).toEmbedding)
  else ∅

/-- Lemma 2.3 (`\label{lem:covering}`) of `arXiv:2507.02649`: for $0 < \alpha < 1$,
$0 < \epsilon < 1$, and $k \le N$, the sparse $\ell_\alpha$ unit ball $\mathbb{B}_{\alpha,k}^N$
admits an internal $\epsilon$-net under the $\ell_\alpha$ quasi-norm of cardinality at most
$(C_{\mathrm{net}}(\alpha) / \epsilon)^k \binom{N}{k}$. -/
theorem exists_sparseLpBall_net {α ε : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hε0 : 0 < ε) (hε1 : ε < 1) {k N : ℕ} (hk : k ≤ N) :
    ∃ N_net : Finset (Fin N → ℝ),
      IsLpQuasiNet α ε (sparseLpBall α k N) N_net ∧
      (N_net.card : ℝ) ≤ (netConst α / ε) ^ k * (Nat.choose N k : ℝ) := by
  obtain ⟨M_ball, ⟨hM_mem, hM_cov⟩, hM_card⟩ := exists_lpBall_net hα0 hα1 hε0 hε1 k
  set supports : Finset (Finset (Fin N)) := (Finset.univ : Finset (Fin N)).powersetCard k
  set N_net : Finset (Fin N → ℝ) := supports.biUnion (netOnSupport M_ball)
  refine ⟨N_net, ⟨?_, ?_⟩, ?_⟩
  · intro y hy
    rcases Finset.mem_biUnion.mp hy with ⟨T, hT_supp, hyT⟩
    have hT : T.card = k := (Finset.mem_powersetCard.mp hT_supp).2
    simp only [netOnSupport, dite_eq_left hT, Finset.mem_image] at hyT
    rcases hyT with ⟨u, huM, rfl⟩
    set e : Fin k ↪ Fin N := (T.orderEmbOfFin hT).toEmbedding
    rw [mem_sparseLpBall_iff]
    refine ⟨?_, isSparseVec_embedSupport e u⟩
    rw [lpQuasiNorm_embedSupport hα0.ne']
    exact mem_lpBall_iff.mp (hM_mem u huM)
  · intro x hx
    rw [mem_sparseLpBall_iff] at hx
    have hsupp_card : (Matrix.sparseSupport x).card ≤ k :=
      Matrix.isSparseVec_iff_card_sparseSupport_le.mp hx.2
    obtain ⟨T, hsupp_sub, hT⟩ := Finset.exists_superset_card_eq hsupp_card (by simpa using hk)
    set e : Fin k ↪ Fin N := (T.orderEmbOfFin hT).toEmbedding
    set u : Fin k → ℝ := fun i ↦ x (e i)
    have hxu : embedSupport e u = x := by
      ext j
      by_cases hj : ∃ i, e i = j
      · rcases hj with ⟨i, rfl⟩
        exact embedSupport_apply_emb e u i
      · have hjT : j ∉ T := by
          intro hjmem
          have hrange : j ∈ Set.range (T.orderEmbOfFin hT) := by
            rw [T.range_orderEmbOfFin hT]
            exact hjmem
          rcases hrange with ⟨i, hi⟩
          exact hj ⟨i, hi⟩
        have hjsupp : j ∉ Matrix.sparseSupport x := fun hm ↦ hjT (hsupp_sub hm)
        have hxj0 : x j = 0 := not_not.mp fun hne ↦ hjsupp (Matrix.mem_sparseSupport_iff.mpr hne)
        have hne_map : j ∉ Finset.univ.map e := by
          simpa [Finset.mem_map] using hj
        rw [embedSupport_apply_not_mem e u hne_map, hxj0]
    have hu_ball : u ∈ lpBall α 1 k := by
      rw [mem_lpBall_iff, ← lpQuasiNorm_embedSupport hα0.ne' e u, hxu]
      exact hx.1
    obtain ⟨v, hvM, huv⟩ := hM_cov u hu_ball
    refine ⟨embedSupport e v, ?_, ?_⟩
    · refine Finset.mem_biUnion.mpr ⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, hT⟩, ?_⟩
      simp only [netOnSupport, dite_eq_left hT, Finset.mem_image]
      exact ⟨v, hvM, rfl⟩
    · rw [← hxu, ← embedSupport_sub, lpQuasiNorm_embedSupport hα0.ne']
      exact huv
  · have hcard1 : N_net.card ≤ ∑ T ∈ supports, (netOnSupport M_ball T).card :=
      Finset.card_biUnion_le
    have hcard2 : ∑ T ∈ supports, (netOnSupport M_ball T).card ≤ ∑ _ ∈ supports, M_ball.card := by
      refine Finset.sum_le_sum fun T _ ↦ ?_
      by_cases hT : T.card = k
      · simp only [netOnSupport, dite_eq_left hT]
        exact Finset.card_image_le
      · simp [netOnSupport, dite_eq_right_iff.mpr (fun h ↦ (hT h).elim)]
    have hcard3 : N_net.card ≤ Nat.choose N k * M_ball.card := by
      calc N_net.card ≤ ∑ _ ∈ supports, M_ball.card := hcard1.trans hcard2
        _ = supports.card * M_ball.card := by simp
        _ = Nat.choose N k * M_ball.card := by
          simp [supports, Finset.card_powersetCard]
    have hcard_real : (N_net.card : ℝ) ≤ (Nat.choose N k : ℝ) * (M_ball.card : ℝ) := by
      exact_mod_cast hcard3
    calc (N_net.card : ℝ) ≤ (Nat.choose N k : ℝ) * (M_ball.card : ℝ) := hcard_real
      _ ≤ (Nat.choose N k : ℝ) * (netConst α / ε) ^ k :=
        mul_le_mul_of_nonneg_left hM_card (Nat.cast_nonneg _)
      _ = (netConst α / ε) ^ k * (Nat.choose N k : ℝ) := mul_comm _ _

end SparseLpBallCovering

end Papers.arxiv_2507_02649
