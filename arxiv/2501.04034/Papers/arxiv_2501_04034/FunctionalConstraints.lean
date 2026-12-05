module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad S. Alkousa, Belal A. Alashqar,
   Fedor S. Stonyakin, Tarek Nabhani, Seydamet S. Ablaev, "Mirror Descent Methods with Weighting
   Scheme for Outputs for Constrained Variational Inequality Problems", arXiv:2501.04034,
   https://arxiv.org/abs/2501.04034. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_04034.Defs
public import Papers.arxiv_2501_04034.MirrorDescent
public import PaperLib.Analysis.Convex.MaxAffineEnvelope

import PaperLib.Analysis.Convex.DirectionalDerivative
import PaperLib.Optimization.FirstOrder.AdaptiveStepsize
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # Mirror Descent for Variational Inequalities with Functional Constraints

Section 4 of `arXiv:2501.04034` formalized under standard Lean axioms on canonical `Mathlib`,
`TauCeti`, and `PaperLib` carriers.

## Formalization Notes (`main_old.tex`)
- `\label{theo:alg_func_cons}` and `\eqref{stop_criter1_alg2}` write `<`, needing `J.Nonempty`
  (and `I.Nonempty` for `weightedAvg`); `_main_ineq` gives `≤`, `_strict` gives `<`.
- `\eqref{main_func_cons_1}`–`\eqref{main_func_cons_2}` write `g_i(x) ≤ 0` / `g(x) ≤ 0` for
  `∀ x`; `IsFuncVIProblemSol` states `g_i(x^*) ≤ 0` at `x^*`.
- `\eqref{eq_nnnn}` and `|I| ≠ 0` hold for `m ≥ -1, M_g > 0, R ≥ 0, σ > 0, ε > 0`;
  `remark_reverse_ineq_at_one` holds for `R ≥ 0`. -/

public section

open Filter Set
open scoped BigOperators
namespace Papers.arxiv_2501_04034

/-- **Bounded subgradient existence on a convex set**: for convex `Q : Set E` and convex
`M_g`-Lipschitz `g : E → ℝ` on `Q` (`0 ≤ M_g`), every `x ∈ Q` admits `ℓ : StrongDual ℝ E` with
`‖ℓ‖ ≤ M_g` and `g x + ℓ (y - x) ≤ g y` for all `y ∈ Q`. -/
theorem exists_bounded_subgradient_of_convexOn_lipschitz {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Q : Set E} (hQ_conv : Convex ℝ Q) {g : E → ℝ} (hg_conv : ConvexOn ℝ Q g)
    {M_g : ℝ} (hMg : 0 ≤ M_g) (hg_lip : ∀ x ∈ Q, ∀ y ∈ Q, |g x - g y| ≤ M_g * ‖x - y‖) {x : E}
    (hx : x ∈ Q) : ∃ ℓ : StrongDual ℝ E, ‖ℓ‖ ≤ M_g ∧ ∀ y ∈ Q, g x + ℓ (y - x) ≤ g y := by
  classical
  let gExt : E → ℝ := fun y ↦ sInf ((fun z : E ↦ g z + M_g * ‖y - z‖) '' Q)
  have hBdd (y : E) : BddBelow ((fun z : E ↦ g z + M_g * ‖y - z‖) '' Q) := ⟨g x - M_g * ‖y - x‖, by
    rintro _ ⟨z, hz, rfl⟩; nlinarith [(abs_le.mp (hg_lip x hx z hz)).2, mul_le_mul_of_nonneg_left
      (norm_sub_rev x y ▸ sub_add_sub_cancel x y z ▸ norm_add_le _ _) hMg]⟩
  have hgExt_eq : ∀ z ∈ Q, gExt z = g z := fun z hz ↦ le_antisymm
    (csInf_le (hBdd z) ⟨z, hz, by simp⟩) (le_csInf ⟨_, ⟨z, hz, rfl⟩⟩ fun _ ⟨u, hu, h⟩ ↦
      h ▸ by linarith [(abs_le.mp (hg_lip z hz u hu)).2])
  have hgExt_lip : ∀ u v : E, |gExt u - gExt v| ≤ M_g * ‖u - v‖ :=
    have hd (u v : E) : gExt u - gExt v ≤ M_g * ‖u - v‖ := sub_le_iff_le_add'.mpr
      (sub_le_iff_le_add.mp (le_csInf ⟨_, ⟨x, hx, rfl⟩⟩ fun _ ⟨z, hz, h⟩ ↦ h ▸ by
        nlinarith [csInf_le (hBdd u) ⟨z, hz, rfl⟩, mul_le_mul_of_nonneg_left
          (sub_add_sub_cancel u v z ▸ norm_add_le (u - v) (v - z)) hMg]))
    fun u v ↦ abs_sub_le_iff.mpr ⟨hd u v, by simpa only [norm_sub_rev] using hd v u⟩
  have hgExt_cont : Continuous gExt := (LipschitzWith.of_dist_le_mul (K := ⟨M_g, hMg⟩)
    fun u v ↦ by rw [Real.dist_eq, dist_eq_norm]; exact hgExt_lip u v).continuous
  have hgExt_conv : ConvexOn ℝ univ gExt := ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ by
    rcases ha.eq_or_lt with rfl | ha_pos; · simp [show b = 1 by linarith]
    rcases hb.eq_or_lt with rfl | hb_pos; · simp [show a = 1 by linarith]
    have h1 : ∀ z₂ ∈ Q, (gExt (a • u + b • v) - b * (g z₂ + M_g * ‖v - z₂‖)) / a ≤ gExt u :=
      fun z₂ hz₂ ↦ le_csInf ⟨_, ⟨x, hx, rfl⟩⟩ fun _ ⟨z₁, hz₁, h⟩ ↦ h ▸ (div_le_iff₀ ha_pos).mpr (by
        have hnorm : ‖a • u + b • v - (a • z₁ + b • z₂)‖ ≤ a * ‖u - z₁‖ + b * ‖v - z₂‖ := by
          rw [add_sub_add_comm, ← smul_sub, ← smul_sub]; simpa [norm_smul, Real.norm_of_nonneg ha,
            Real.norm_of_nonneg hb] using norm_add_le (a • (u - z₁)) (b • (v - z₂))
        linarith [show g (a • z₁ + b • z₂) ≤ a * g z₁ + b * g z₂ by
            simpa [smul_eq_mul] using hg_conv.2 hz₁ hz₂ ha hb hab,
          mul_le_mul_of_nonneg_left hnorm hMg,
          csInf_le (hBdd (a • u + b • v)) ⟨_, hQ_conv hz₁ hz₂ ha hb hab, rfl⟩])
    simp only [smul_eq_mul]
    linarith [((div_le_iff₀' hb_pos).mp (le_csInf ⟨_, ⟨x, hx, rfl⟩⟩ fun _ ⟨z₂, hz₂, h⟩ ↦
      h ▸ (div_le_iff₀ hb_pos).mpr (by linarith [(div_le_iff₀ ha_pos).mp (h1 z₂ hz₂)])) :
      gExt (a • u + b • v) - a * gExt u ≤ b * gExt v)]⟩
  obtain ⟨ℓ, hℓ⟩ :=
    TauCeti.nonempty_subdifferential_ite hgExt_conv (by simp) hgExt_cont.continuousAt
  exact ⟨ℓ, (TauCeti.lipschitzOn_iff_forall_mem_subdifferential_norm_le isOpen_univ hgExt_conv
    hgExt_cont.continuousOn hMg).mp (fun u _ v _ ↦ hgExt_lip u v) x (mem_univ x) ℓ hℓ,
    fun y hy ↦ by
      simpa only [LinearMap.flip_apply, topDualPairing_apply, hgExt_eq x hx, hgExt_eq y hy]
        using (TauCeti.mem_subdifferential_ite_iff (topDualPairing ℝ E).flip (mem_univ x)).mp
          hℓ y (mem_univ y)⟩

section MaxConstraint
variable {E ι : Type*} [Fintype ι] [Nonempty ι]
/-- Finite pointwise maximum constraint `g x = max_{i} g_i x`. -/
def maxConstraint (g : ι → E → ℝ) (x : E) : ℝ :=
  TauCeti.finsetSupFun Finset.univ Finset.univ_nonempty g x
/-- Definitional unfolding of `maxConstraint`. -/
theorem maxConstraint_def (g : ι → E → ℝ) (x : E) :
    maxConstraint g x = (Finset.univ : Finset ι).sup' Finset.univ_nonempty (fun i ↦ g i x) :=
  TauCeti.finsetSupFun_def Finset.univ Finset.univ_nonempty g x
/-- Each component constraint `g i x` is bounded above by `maxConstraint g x`. -/
theorem le_maxConstraint (g : ι → E → ℝ) (i : ι) (x : E) : g i x ≤ maxConstraint g x :=
  TauCeti.le_finsetSupFun Finset.univ_nonempty g (Finset.mem_univ i) x
/-- Characterization of `maxConstraint g x ≤ b`. -/
@[simp, grind =] theorem maxConstraint_le_iff {g : ι → E → ℝ} {x : E} {b : ℝ} :
    maxConstraint g x ≤ b ↔ ∀ i, g i x ≤ b := by
  rw [maxConstraint, TauCeti.finsetSupFun_le_iff]; simp
/-- Attainment of `maxConstraint g x` by some constraint index `i`. -/
theorem exists_eq_maxConstraint (g : ι → E → ℝ) (x : E) : ∃ i : ι, g i x = maxConstraint g x :=
  let ⟨i, _, hi⟩ := TauCeti.exists_mem_finsetSupFun_eq Finset.univ_nonempty g x; ⟨i, hi⟩
/-- Convexity of `maxConstraint g` on `Q` when each `g i` is convex on `Q`. -/
theorem convexOn_maxConstraint [AddCommMonoid E] [Module ℝ E] {Q : Set E} {g : ι → E → ℝ}
    (hg : ∀ i, ConvexOn ℝ Q (g i)) : ConvexOn ℝ Q (maxConstraint g) :=
  TauCeti.convexOn_finsetSupFun Finset.univ_nonempty fun i _ ↦ hg i
/-- Lipschitz continuity of `maxConstraint g` on `Q` with constant `max_i M_i`. -/
theorem lipschitzOn_maxConstraint [NormedAddCommGroup E] {Q : Set E} {g : ι → E → ℝ} {M : ι → ℝ}
    (hM : ∀ i, ∀ x ∈ Q, ∀ y ∈ Q, |g i x - g i y| ≤ M i * ‖x - y‖) :
    ∀ x ∈ Q, ∀ y ∈ Q, |maxConstraint g x - maxConstraint g y| ≤
      (Finset.univ : Finset ι).sup' Finset.univ_nonempty M * ‖x - y‖ :=
  have hd (u) (hu : u ∈ Q) (v) (hv : v ∈ Q) : maxConstraint g u - maxConstraint g v ≤
      (Finset.univ : Finset ι).sup' Finset.univ_nonempty M * ‖u - v‖ := by
    obtain ⟨i, _⟩ := exists_eq_maxConstraint g u
    linarith [le_maxConstraint g i v, (abs_le.mp (hM i u hu v hv)).2, mul_le_mul_of_nonneg_right
      (Finset.le_sup' M (Finset.mem_univ i)) (norm_nonneg (u - v))]
  fun x hx y hy ↦ abs_sub_le_iff.mpr ⟨hd x hx y hy, by simpa [norm_sub_rev] using hd y hy x hx⟩
end MaxConstraint

section FunctionalSolDefs
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- Functional-constraint Minty VI solution (`xStar ∈ Q` and `g i xStar ≤ 0`). -/
def IsFuncVIProblemSol {ι : Type*} (Q : Set E) (F : E → StrongDual ℝ E) (g : ι → E → ℝ)
    (xStar : E) : Prop := IsMintyVISol Q F xStar ∧ ∀ i, g i xStar ≤ 0
/-- Definitional unfolding of `IsFuncVIProblemSol`. -/
theorem isFuncVIProblemSol_def {ι : Type*} (Q : Set E) (F : E → StrongDual ℝ E) (g : ι → E → ℝ)
    (xStar : E) :
    IsFuncVIProblemSol Q F g xStar = (IsMintyVISol Q F xStar ∧ ∀ i, g i xStar ≤ 0) := (rfl)
/-- Logical equivalence unfolding `IsFuncVIProblemSol`. -/
@[simp, grind =] lemma isFuncVIProblemSol_iff {ι : Type*} {Q : Set E} {F : E → StrongDual ℝ E}
    {g : ι → E → ℝ} {xStar : E} :
    IsFuncVIProblemSol Q F g xStar ↔ IsMintyVISol Q F xStar ∧ ∀ i, g i xStar ≤ 0 := Iff.rfl
/-- Equivalence between `IsFuncVIProblemSol` and the single max-constraint formulation. -/
theorem isFuncVIProblemSol_iff_maxConstraint {ι : Type*} [Fintype ι] [Nonempty ι] {Q : Set E}
    {F : E → StrongDual ℝ E} {g : ι → E → ℝ} {xStar : E} :
    IsFuncVIProblemSol Q F g xStar ↔ IsMintyVISol Q F xStar ∧ maxConstraint g xStar ≤ 0 := by
  rw [isFuncVIProblemSol_iff, maxConstraint_le_iff]
/-- Approximate `ε`-solution of the functional-constraint variational inequality. -/
def IsEpsFuncVISol (Q : Set E) (F : E → StrongDual ℝ E) (g : E → ℝ) (ε : ℝ) (xHat : E) : Prop :=
  xHat ∈ Q ∧ (∀ x ∈ Q, F x (xHat - x) ≤ ε) ∧ g xHat ≤ ε
/-- Definitional unfolding of `IsEpsFuncVISol`. -/
theorem isEpsFuncVISol_def (Q : Set E) (F : E → StrongDual ℝ E) (g : E → ℝ) (ε : ℝ) (xHat : E) :
    IsEpsFuncVISol Q F g ε xHat = (xHat ∈ Q ∧ (∀ x ∈ Q, F x (xHat - x) ≤ ε) ∧ g xHat ≤ ε) := (rfl)
/-- Logical equivalence unfolding `IsEpsFuncVISol`. -/
@[simp, grind =] lemma isEpsFuncVISol_iff {Q : Set E} {F : E → StrongDual ℝ E} {g : E → ℝ}
    {ε : ℝ} {xHat : E} :
    IsEpsFuncVISol Q F g ε xHat ↔ xHat ∈ Q ∧ (∀ x ∈ Q, F x (xHat - x) ≤ ε) ∧ g xHat ≤ ε := Iff.rfl
/-- Gap characterization of `IsEpsFuncVISol` on compact `Q` with continuous `F`. -/
theorem isEpsFuncVISol_iff_restrictedGap_le {Q : Set E} {F : E → StrongDual ℝ E} {g : E → ℝ}
    {ε : ℝ} {xHat : E} (hxHat : xHat ∈ Q) (hQ_comp : IsCompact Q) (hF : ContinuousOn F Q) :
    IsEpsFuncVISol Q F g ε xHat ↔ restrictedGap Q F xHat ≤ ε ∧ g xHat ≤ ε := by
  rw [isEpsFuncVISol_iff, restrictedGap_le_iff hQ_comp ⟨xHat, hxHat⟩ hF]
  exact ⟨(·.2), (⟨hxHat, ·⟩)⟩
end FunctionalSolDefs

section Steps
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (Q : Set E) (ψ : E → ℝ) (F : E → StrongDual ℝ E) (g : E → ℝ) (sg : E → StrongDual ℝ E)
  (γF γg : ℕ → ℝ)
/-- One step of Algorithm 2 (`alg:MD_func_cons`), switching on `g x ≤ ε`. -/
noncomputable def funcMirrorDescentStep (ε : ℝ) (k : ℕ) (x : E) : E := by
  classical exact if g x ≤ ε then Optimization.bregmanProx Q ψ (F x) (1 / γF k) x
  else Optimization.bregmanProx Q ψ (sg x) (1 / γg k) x
/-- Definitional unfolding of `funcMirrorDescentStep`. -/
theorem funcMirrorDescentStep_def (ε : ℝ) (k : ℕ) (x : E) :
    funcMirrorDescentStep Q ψ F g sg γF γg ε k x = @ite E (g x ≤ ε) (Classical.propDecidable _)
      (Optimization.bregmanProx Q ψ (F x) (1 / γF k) x)
      (Optimization.bregmanProx Q ψ (sg x) (1 / γg k) x) := (rfl)
/-- Productive-step evaluation of `funcMirrorDescentStep` when `g x ≤ ε`. -/
theorem funcMirrorDescentStep_of_le {ε : ℝ} {k : ℕ} {x : E} (h : g x ≤ ε) :
    funcMirrorDescentStep Q ψ F g sg γF γg ε k x =
      Optimization.bregmanProx Q ψ (F x) (1 / γF k) x := ite_eq_left_iff.mpr fun hn ↦ (hn h).elim
/-- Non-productive-step evaluation of `funcMirrorDescentStep` when `ε < g x`. -/
theorem funcMirrorDescentStep_of_gt {ε : ℝ} {k : ℕ} {x : E} (h : ε < g x) :
    funcMirrorDescentStep Q ψ F g sg γF γg ε k x =
      Optimization.bregmanProx Q ψ (sg x) (1 / γg k) x :=
  ite_eq_right_iff.mpr fun hle ↦ (not_le_of_gt h hle).elim
/-- Iterates of Algorithm 2 (`alg:MD_func_cons`): `x₁` at `0` and `1`, stepped for `k ≥ 1`. -/
noncomputable def funcMirrorDescentIter (ε : ℝ) (x₁ : E) : ℕ → E
  | 0 | 1 => x₁ | n + 2 => funcMirrorDescentStep Q ψ F g sg γF γg ε (n + 1)
    (funcMirrorDescentIter ε x₁ (n + 1))
/-- Base value at index `0` for `funcMirrorDescentIter`. -/
@[simp] theorem funcMirrorDescentIter_zero (ε : ℝ) (x₁ : E) :
    funcMirrorDescentIter Q ψ F g sg γF γg ε x₁ 0 = x₁ := (rfl)
/-- Initial iterate `x¹ = x₁` at index `1` for `funcMirrorDescentIter`. -/
@[simp] theorem funcMirrorDescentIter_one (ε : ℝ) (x₁ : E) :
    funcMirrorDescentIter Q ψ F g sg γF γg ε x₁ 1 = x₁ := (rfl)
/-- Recursive step of `funcMirrorDescentIter` at index `n + 2`. -/
theorem funcMirrorDescentIter_add_two (ε : ℝ) (x₁ : E) (n : ℕ) :
    funcMirrorDescentIter Q ψ F g sg γF γg ε x₁ (n + 2) = funcMirrorDescentStep Q ψ F g sg γF γg ε
      (n + 1) (funcMirrorDescentIter Q ψ F g sg γF γg ε x₁ (n + 1)) := (rfl)
/-- Recursive step of `funcMirrorDescentIter` for any index `k ≥ 1`. -/
theorem funcMirrorDescentIter_succ (ε : ℝ) (x₁ : E) {k : ℕ} (hk : 1 ≤ k) :
    funcMirrorDescentIter Q ψ F g sg γF γg ε x₁ (k + 1) = funcMirrorDescentStep Q ψ F g sg γF γg ε
      k (funcMirrorDescentIter Q ψ F g sg γF γg ε x₁ k) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk; rfl
/-- Domain invariance of `funcMirrorDescentIter` when `x₁ ∈ Q`, `Q` compact, `ψ` continuous. -/
theorem funcMirrorDescentIter_mem {Q : Set E} {ψ : E → ℝ} {F : E → StrongDual ℝ E} {g : E → ℝ}
    {sg : E → StrongDual ℝ E} {γF γg : ℕ → ℝ} {ε : ℝ} {x₁ : E} (hx₁ : x₁ ∈ Q)
    (hQ_comp : IsCompact Q) (hψ_cont : ContinuousOn ψ Q) (k : ℕ) :
    funcMirrorDescentIter Q ψ F g sg γF γg ε x₁ k ∈ Q := by
  rcases k with _ | _ | n <;> [exact hx₁; exact hx₁;
    (rw [funcMirrorDescentIter_add_two, funcMirrorDescentStep_def]
     split_ifs <;> exact Optimization.bregmanProx_mem _ _ _ hQ_comp ⟨x₁, hx₁⟩ hψ_cont)]
end Steps

section Partition
variable {E : Type*}
/-- Set of productive step indices `I = {k ∈ Icc 1 N | g (seq k) ≤ ε}`. -/
noncomputable def productiveIndices (g : E → ℝ) (ε : ℝ) (seq : ℕ → E) (N : ℕ) : Finset ℕ := by
  classical exact (Finset.Icc 1 N).filter (fun k ↦ g (seq k) ≤ ε)
/-- Definitional unfolding of `productiveIndices`. -/
theorem productiveIndices_def (g : E → ℝ) (ε : ℝ) (seq : ℕ → E) (N : ℕ) :
    productiveIndices g ε seq N =
      @Finset.filter ℕ (fun k ↦ g (seq k) ≤ ε) (Classical.decPred _) (Finset.Icc 1 N) := (rfl)
/-- Membership criterion for `productiveIndices`. -/
@[simp, grind =] lemma mem_productiveIndices_iff {g : E → ℝ} {ε : ℝ} {seq : ℕ → E} {N k : ℕ} :
    k ∈ productiveIndices g ε seq N ↔ 1 ≤ k ∧ k ≤ N ∧ g (seq k) ≤ ε := by
  classical simp [productiveIndices_def, Finset.mem_Icc, and_assoc]
/-- Set of non-productive step indices `J = {k ∈ Icc 1 N | ε < g (seq k)}`. -/
noncomputable def nonProductiveIndices (g : E → ℝ) (ε : ℝ) (seq : ℕ → E) (N : ℕ) : Finset ℕ := by
  classical exact (Finset.Icc 1 N).filter (fun k ↦ ε < g (seq k))
/-- Definitional unfolding of `nonProductiveIndices`. -/
theorem nonProductiveIndices_def (g : E → ℝ) (ε : ℝ) (seq : ℕ → E) (N : ℕ) :
    nonProductiveIndices g ε seq N =
      @Finset.filter ℕ (fun k ↦ ε < g (seq k)) (Classical.decPred _) (Finset.Icc 1 N) := (rfl)
/-- Membership criterion for `nonProductiveIndices`. -/
@[simp, grind =] lemma mem_nonProductiveIndices_iff {g : E → ℝ} {ε : ℝ} {seq : ℕ → E} {N k : ℕ} :
    k ∈ nonProductiveIndices g ε seq N ↔ 1 ≤ k ∧ k ≤ N ∧ ε < g (seq k) := by
  classical simp [nonProductiveIndices_def, Finset.mem_Icc, and_assoc]
/-- Combined step size `γ_k`: equals `γF k` if `g (seq k) ≤ ε` and `γg k` otherwise. -/
noncomputable def combinedStepSize (g : E → ℝ) (ε : ℝ) (seq : ℕ → E) (γF γg : ℕ → ℝ) (k : ℕ) :
    ℝ := by classical exact if g (seq k) ≤ ε then γF k else γg k
/-- Definitional unfolding of `combinedStepSize`. -/
theorem combinedStepSize_def (g : E → ℝ) (ε : ℝ) (seq : ℕ → E) (γF γg : ℕ → ℝ) (k : ℕ) :
    combinedStepSize g ε seq γF γg k =
      @ite ℝ (g (seq k) ≤ ε) (Classical.propDecidable _) (γF k) (γg k) := (rfl)
/-- Evaluation of `combinedStepSize` on a productive step (`g (seq k) ≤ ε`). -/
theorem combinedStepSize_of_le (g : E → ℝ) {ε : ℝ} (seq : ℕ → E) (γF γg : ℕ → ℝ) {k : ℕ}
    (h : g (seq k) ≤ ε) : combinedStepSize g ε seq γF γg k = γF k :=
  ite_eq_left_iff.mpr fun hn ↦ (hn h).elim
/-- Evaluation of `combinedStepSize` on a non-productive step (`ε < g (seq k)`). -/
theorem combinedStepSize_of_gt (g : E → ℝ) {ε : ℝ} (seq : ℕ → E) (γF γg : ℕ → ℝ) {k : ℕ}
    (h : ε < g (seq k)) : combinedStepSize g ε seq γF γg k = γg k :=
  ite_eq_right_iff.mpr fun hle ↦ (not_le_of_gt h hle).elim
/-- `productiveIndices` and `nonProductiveIndices` are disjoint. -/
theorem productive_disjoint_nonProductive (g : E → ℝ) (ε : ℝ) (seq : ℕ → E) (N : ℕ) :
    Disjoint (productiveIndices g ε seq N) (nonProductiveIndices g ε seq N) :=
  Finset.disjoint_left.mpr fun _ hI hJ ↦
    not_le_of_gt (mem_nonProductiveIndices_iff.mp hJ).2.2 (mem_productiveIndices_iff.mp hI).2.2
/-- The union of `productiveIndices` and `nonProductiveIndices` is `Finset.Icc 1 N`. -/
theorem productive_union_nonProductive (g : E → ℝ) (ε : ℝ) (seq : ℕ → E) (N : ℕ) :
    productiveIndices g ε seq N ∪ nonProductiveIndices g ε seq N = Finset.Icc 1 N := by
  ext k; simp only [Finset.mem_union, mem_productiveIndices_iff, mem_nonProductiveIndices_iff,
    Finset.mem_Icc]; have := le_or_gt (g (seq k)) ε; tauto
/-- Partition identity splitting a sum over `Finset.Icc 1 N` into `I` and `J`. -/
theorem sum_productive_add_nonProductive {M : Type*} [AddCommMonoid M] (g : E → ℝ) (ε : ℝ)
    (seq : ℕ → E) (N : ℕ) (f : ℕ → M) :
    (∑ k ∈ productiveIndices g ε seq N, f k) + ∑ k ∈ nonProductiveIndices g ε seq N, f k =
      ∑ k ∈ Finset.Icc 1 N, f k := by
  rw [← Finset.sum_union (productive_disjoint_nonProductive g ε seq N),
    productive_union_nonProductive]
private lemma combinedStepSize_pos_on_I_and_J {g : E → ℝ} {ε : ℝ} {seq : ℕ → E} {γF γg : ℕ → ℝ}
    {N : ℕ} (hγ : ∀ k ∈ Finset.Icc 1 N, 0 < combinedStepSize g ε seq γF γg k) :
    (∀ k ∈ productiveIndices g ε seq N, 0 < γF k) ∧
      (∀ k ∈ nonProductiveIndices g ε seq N, 0 < γg k) :=
  ⟨fun k hk ↦ let ⟨h1, h2, h⟩ := mem_productiveIndices_iff.mp hk
    combinedStepSize_of_le g seq γF γg h ▸ hγ k (Finset.mem_Icc.mpr ⟨h1, h2⟩),
   fun k hk ↦ let ⟨h1, h2, h⟩ := mem_nonProductiveIndices_iff.mp hk
    combinedStepSize_of_gt g seq γF γg h ▸ hγ k (Finset.mem_Icc.mpr ⟨h1, h2⟩)⟩
end Partition

section MainTheorem
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
private lemma funcMirrorDescent_one_step_aux {Q : Set E} (hQ_comp : IsCompact Q) {ψ : E → ℝ}
    (hψ_cont : ContinuousOn ψ Q) {σ : ℝ} (hψ_sc : StrongConvexOn Q σ ψ) (hσ : 0 < σ)
    (hψ_diff : ∀ z ∈ Q, DifferentiableAt ℝ ψ z) {x₁ xk xk1 x : E} (hx₁ : x₁ ∈ Q) (hxk : xk ∈ Q)
    (hxk1 : xk1 ∈ Q) (hx : x ∈ Q) {v : StrongDual ℝ E} {s : ℝ} (hs : 0 < s) (hxk1_eq : xk1 =
      Optimization.bregmanProx Q ψ v (1 / s) xk) : v (xk - x) ≤ s⁻¹ * (bregmanDivergence ψ x xk -
      bregmanDivergence ψ x xk1) + s / (2 * σ) * ‖v‖ ^ 2 :=
  (Optimization.bregman_prox_mirror_step_le hψ_sc hσ (one_div_pos.mpr hs) hxk1 hxk hx (hxk1_eq ▸
    Optimization.isMinOn_bregmanProx _ _ _ hQ_comp ⟨x₁, hx₁⟩ hψ_cont) (hψ_diff _ hxk1)
    (hψ_diff _ hxk)).trans_eq (by rw [one_div]; congr 2; field_simp [hs.ne', hσ.ne'])

/-- **One-step inequality on productive steps**. -/
theorem funcMirrorDescent_one_step_productive {Q : Set E} (hQ_comp : IsCompact Q) {ψ : E → ℝ}
    (hψ_cont : ContinuousOn ψ Q) {σ : ℝ} (hψ_sc : StrongConvexOn Q σ ψ) (hσ : 0 < σ)
    (hψ_diff : ∀ z ∈ Q, DifferentiableAt ℝ ψ z) {F : E → StrongDual ℝ E} {g : E → ℝ}
    {sg : E → StrongDual ℝ E} {γF γg : ℕ → ℝ} {ε : ℝ} {x₁ : E} (hx₁ : x₁ ∈ Q) {k : ℕ}
    (hγF : 0 < γF k) (hk : 1 ≤ k)
    (hprod : g (funcMirrorDescentIter Q ψ F g sg γF γg ε x₁ k) ≤ ε) {x : E} (hx : x ∈ Q) :
    let seq := funcMirrorDescentIter Q ψ F g sg γF γg ε x₁
    F (seq k) (seq k - x) ≤ (γF k)⁻¹ * (bregmanDivergence ψ x (seq k) -
      bregmanDivergence ψ x (seq (k + 1))) + γF k / (2 * σ) * ‖F (seq k)‖ ^ 2 :=
  funcMirrorDescent_one_step_aux hQ_comp hψ_cont hψ_sc hσ hψ_diff hx₁ (funcMirrorDescentIter_mem
    hx₁ hQ_comp hψ_cont k) (funcMirrorDescentIter_mem hx₁ hQ_comp hψ_cont (k + 1)) hx hγF
    ((funcMirrorDescentIter_succ _ _ _ _ _ _ _ _ _ hk).trans (funcMirrorDescentStep_of_le _ _ _ _ _
      _ _ hprod))

/-- **One-step inequality on non-productive steps**. -/
theorem funcMirrorDescent_one_step_nonProductive {Q : Set E} (hQ_comp : IsCompact Q) {ψ : E → ℝ}
    (hψ_cont : ContinuousOn ψ Q) {σ : ℝ} (hψ_sc : StrongConvexOn Q σ ψ) (hσ : 0 < σ)
    (hψ_diff : ∀ z ∈ Q, DifferentiableAt ℝ ψ z) {F : E → StrongDual ℝ E} {g : E → ℝ}
    {sg : E → StrongDual ℝ E} {γF γg : ℕ → ℝ} {ε : ℝ} {x₁ : E} (hx₁ : x₁ ∈ Q) {k : ℕ}
    (hγg : 0 < γg k) (hk : 1 ≤ k)
    (hnprod : ε < g (funcMirrorDescentIter Q ψ F g sg γF γg ε x₁ k)) {x : E} (hx : x ∈ Q) :
    let seq := funcMirrorDescentIter Q ψ F g sg γF γg ε x₁
    sg (seq k) (seq k - x) ≤ (γg k)⁻¹ * (bregmanDivergence ψ x (seq k) -
      bregmanDivergence ψ x (seq (k + 1))) + γg k / (2 * σ) * ‖sg (seq k)‖ ^ 2 :=
  funcMirrorDescent_one_step_aux hQ_comp hψ_cont hψ_sc hσ hψ_diff hx₁ (funcMirrorDescentIter_mem
    hx₁ hQ_comp hψ_cont k) (funcMirrorDescentIter_mem hx₁ hQ_comp hψ_cont (k + 1)) hx hγg
    ((funcMirrorDescentIter_succ _ _ _ _ _ _ _ _ _ hk).trans (funcMirrorDescentStep_of_gt _ _ _ _ _
      _ _ hnprod))

/-- **Bregman divergence telescoping bound** for positive non-increasing weights `w` on `1..N`. -/
theorem bregmanDivergence_telescope_le {Q : Set E} {ψ : E → ℝ} {σ R : ℝ}
    (hψ_sc : StrongConvexOn Q σ ψ) (hσ : 0 ≤ σ) (hψ_diff : ∀ z ∈ Q, DifferentiableAt ℝ ψ z)
    (hR_bd : ∀ x ∈ Q, ∀ y ∈ Q, bregmanDivergence ψ x y ≤ R) {seq : ℕ → E}
    (hseq : ∀ k, seq k ∈ Q) {w : ℕ → ℝ} {N : ℕ} (hw_pos : ∀ k ∈ Finset.Icc 1 N, 0 < w k)
    (hw_anti : ∀ k ∈ Finset.Icc 1 (N - 1), w (k + 1) ≤ w k) {m : ℝ} (hm : -1 ≤ m)
    (hN : 1 ≤ N) {x : E} (hx : x ∈ Q) : ∑ k ∈ Finset.Icc 1 N, (w k) ^ (-(m + 1)) *
      (bregmanDivergence ψ x (seq k) - bregmanDivergence ψ x (seq (k + 1))) ≤
        R / (w N) ^ (m + 1) := by
  cases N with | zero => omega | succ n =>
  refine (le_of_eq_of_le (by
      rw [show Finset.Icc 1 (n + 1) = Finset.Ico 1 (n + 2) by ext; simp; omega,
        Finset.sum_Ico_eq_sum_range]; simp only [add_comm 1, add_assoc]; rfl)
    (Optimization.sum_mul_sub_le_mul_of_bdd (Real.rpow_nonneg (hw_pos 1 (Finset.mem_Icc.mpr
      ⟨le_rfl, n.succ_pos⟩)).le _) (fun i hi ↦ by
        have ha := hw_anti (i + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        have hp := hw_pos (i + 2) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        rw [Real.rpow_neg (hp.le.trans ha), Real.rpow_neg hp.le]; exact inv_anti₀
          (Real.rpow_pos_of_pos hp _) (Real.rpow_le_rpow hp.le ha (by linarith)))
      (le_trans (by positivity) (bregmanDivergence_ge_strongConvex hψ_sc hx (hseq (n + 2))
        (hψ_diff _ (hseq (n + 2))))) fun t _ ↦ hR_bd x hx (seq (t + 1)) (hseq (t + 1)))).trans_eq
    (by rw [Real.rpow_neg (hw_pos (n + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)).le,
      div_eq_mul_inv, mul_comm])

private lemma sum_rpow_neg_step_le {S : Finset ℕ} {w γ : ℕ → ℝ} (m σ c : ℝ) (ΔD a b : ℕ → ℝ)
    (hw : ∀ k ∈ S, 0 < w k) (hweq : ∀ k ∈ S, w k = γ k)
    (hstep : ∀ k ∈ S, a k ≤ (w k)⁻¹ * ΔD k + w k / (2 * σ) * b k + c) :
    ∑ k ∈ S, (w k) ^ (-m) * a k ≤ ∑ k ∈ S, (γ k) ^ (-(m + 1)) * ΔD k +
      (2 * σ)⁻¹ * ∑ k ∈ S, b k / (w k) ^ (m - 1) + c * ∑ k ∈ S, (w k) ^ (-m) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k hk ↦ congrArg (· ^ (-(m + 1))) (hweq k hk) ▸
    (mul_le_mul_of_nonneg_left (hstep k hk) (Real.rpow_pos_of_pos (hw k hk) (-m)).le).trans_eq ?_
  rw [mul_add, mul_add, ← mul_assoc, ← Real.rpow_neg_one (w k), ← Real.rpow_add (hw k hk),
    show -m + -1 = -(m + 1) by ring, show (w k) ^ (-m) * (w k / (2 * σ) * b k) =
      (2 * σ)⁻¹ * (b k * ((w k) ^ (-m) * (w k) ^ (1 : ℝ))) by rw [Real.rpow_one]; ring,
    ← Real.rpow_add (hw k hk), show -m + 1 = -(m - 1) by ring,
    Real.rpow_neg (hw k hk).le (m - 1), ← div_eq_mul_inv, mul_comm ((w k) ^ (-m)) c]

variable {Q : Set E} {ψ : E → ℝ} {σ R D : ℝ} {F : E → StrongDual ℝ E} {δ : ℝ} {g : E → ℝ}
  {sg : E → StrongDual ℝ E} {M_g : ℝ} {x₁ : E} {N : ℕ} {γF γg : ℕ → ℝ} {ε m : ℝ}

/-- Membership of the weighted Algorithm 2 output in `Q` whenever `I.Nonempty`. -/
theorem weightedAvg_funcMirrorDescentIter_mem (hQ_comp : IsCompact Q) (hψ_cont : ContinuousOn ψ Q)
    (hψ_sc : StrongConvexOn Q σ ψ) (hx₁ : x₁ ∈ Q) (hγF_pos : ∀ k ∈ productiveIndices g ε
      (funcMirrorDescentIter Q ψ F g sg γF γg ε x₁) N, 0 < γF k) (m : ℝ) (hI_ne :
      (productiveIndices g ε (funcMirrorDescentIter Q ψ F g sg γF γg ε x₁) N).Nonempty) :
    let seq := funcMirrorDescentIter Q ψ F g sg γF γg ε x₁
    weightedAvg (productiveIndices g ε seq N) γF m seq ∈ Q :=
  weightedAvg_mem hI_ne hγF_pos m hψ_sc.1 fun k _ ↦ funcMirrorDescentIter_mem hx₁ hQ_comp hψ_cont k

/-- Feasibility of the weighted Algorithm 2 output: `g (weightedAvg I γF m seq) ≤ ε`. -/
theorem maxConstraint_weightedAvg_le_eps (hQ_comp : IsCompact Q) (hψ_cont : ContinuousOn ψ Q)
    (hg_conv : ConvexOn ℝ Q g) (hx₁ : x₁ ∈ Q) (hγF_pos : ∀ k ∈ productiveIndices g ε
      (funcMirrorDescentIter Q ψ F g sg γF γg ε x₁) N, 0 < γF k) (m : ℝ) (hI_ne :
      (productiveIndices g ε (funcMirrorDescentIter Q ψ F g sg γF γg ε x₁) N).Nonempty) :
    let seq := funcMirrorDescentIter Q ψ F g sg γF γg ε x₁
    g (weightedAvg (productiveIndices g ε seq N) γF m seq) ≤ ε := by
  intro seq; let I := productiveIndices g ε seq N; rw [weightedAvg_def]
  have hpos : ∀ k ∈ I, 0 < (γF k) ^ (-m) := fun k hk ↦ Real.rpow_pos_of_pos (hγF_pos k hk) (-m)
  have hsum_pos : 0 < ∑ k ∈ I, (γF k) ^ (-m) := Finset.sum_pos hpos hI_ne
  refine (hg_conv.map_centerMass_le (p := seq) (fun k hk ↦ (hpos k hk).le) hsum_pos fun k _ ↦
    funcMirrorDescentIter_mem hx₁ hQ_comp hψ_cont k).trans ?_
  simp only [Finset.centerMass, smul_eq_mul, Function.comp_apply]
  exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
    (mem_productiveIndices_iff.mp hk).2.2 (hpos k hk).le) (inv_nonneg.mpr hsum_pos.le)).trans_eq
    (by rw [← Finset.sum_mul, inv_mul_cancel_left₀ hsum_pos.ne'])

section MainGapBounds
variable (hQ_comp : IsCompact Q) (hψ_cont : ContinuousOn ψ Q) (hψ_sc : StrongConvexOn Q σ ψ)
  (hσ : 0 < σ) (hψ_diff : ∀ z ∈ Q, DifferentiableAt ℝ ψ z) (hR_bd : ∀ x ∈ Q, ∀ y ∈ Q,
    bregmanDivergence ψ x y ≤ R) (hD_bd : ∀ x ∈ Q, ∀ y ∈ Q, ‖x - y‖ ≤ D)
  (hF_mono : IsDeltaMonotoneOn Q δ F) (hsg : ∀ x ∈ Q, (∀ y ∈ Q, g x + sg x (y - x) ≤ g y) ∧
    ‖sg x‖ ≤ M_g) (hfeas : ∃ xStar ∈ Q, g xStar ≤ 0) (hx₁ : x₁ ∈ Q) (hγ_pos : ∀ k ∈
    Finset.Icc 1 N, 0 < combinedStepSize g ε (funcMirrorDescentIter Q ψ F g sg γF γg ε x₁)
      γF γg k) (hγ_anti : ∀ k ∈ Finset.Icc 1 (N - 1), combinedStepSize g ε
    (funcMirrorDescentIter Q ψ F g sg γF γg ε x₁) γF γg (k + 1) ≤ combinedStepSize g ε
      (funcMirrorDescentIter Q ψ F g sg γF γg ε x₁) γF γg k) (hm : -1 ≤ m) (hN : 1 ≤ N)
  (hI_ne : (productiveIndices g ε (funcMirrorDescentIter Q ψ F g sg γF γg ε x₁) N).Nonempty)
include hQ_comp hψ_cont hψ_sc hσ hψ_diff hR_bd hD_bd hF_mono hsg hfeas hx₁ hγ_pos hγ_anti hm hN
  hI_ne

private lemma funcMirrorDescent_pointwise_bound {x : E} (hx : x ∈ Q) :
    let seq := funcMirrorDescentIter Q ψ F g sg γF γg ε x₁
    let I := productiveIndices g ε seq N; let J := nonProductiveIndices g ε seq N
    let γ := combinedStepSize g ε seq γF γg; let rhs := (∑ k ∈ I, (γF k) ^ (-m))⁻¹ *
      (R / (γ N) ^ (m + 1) + (2 * σ)⁻¹ * ∑ k ∈ I, ‖F (seq k)‖ ^ 2 / (γF k) ^ (m - 1) +
        (2 * σ)⁻¹ * ∑ k ∈ J, ‖sg (seq k)‖ ^ 2 / (γg k) ^ (m - 1) -
        (ε - M_g * D) * ∑ k ∈ J, (γg k) ^ (-m)) + δ
    F x (weightedAvg I γF m seq - x) ≤ rhs ∧
      (J.Nonempty → F x (weightedAvg I γF m seq - x) < rhs) := by
  intro seq I J γ rhs; obtain ⟨hγF_pos, hγg_pos⟩ := combinedStepSize_pos_on_I_and_J hγ_pos
  obtain ⟨xStar, hxStar, hgStar⟩ := hfeas
  have hseq_mem : ∀ k, seq k ∈ Q := funcMirrorDescentIter_mem hx₁ hQ_comp hψ_cont
  let ΔD k := bregmanDivergence ψ x (seq k) - bregmanDivergence ψ x (seq (k + 1))
  have hsumI := sum_rpow_neg_step_le m σ δ ΔD (fun k ↦ F x (seq k - x))
    (fun k ↦ ‖F (seq k)‖ ^ 2) hγF_pos (fun k hk ↦ (combinedStepSize_of_le g seq γF γg
      (mem_productiveIndices_iff.mp hk).2.2).symm) fun k hk ↦ by
    have hk' := mem_productiveIndices_iff.mp hk; linarith [hF_mono.sub_le hx (hseq_mem k),
      funcMirrorDescent_one_step_productive hQ_comp hψ_cont hψ_sc hσ hψ_diff hx₁
        (hγF_pos k hk) hk'.1 hk'.2.2 hx]
  have hsumJ := sum_rpow_neg_step_le m σ 0 ΔD (fun k ↦ g (seq k) - g x)
    (fun k ↦ ‖sg (seq k)‖ ^ 2) hγg_pos (fun k hk ↦ (combinedStepSize_of_gt g seq γF γg
      (mem_nonProductiveIndices_iff.mp hk).2.2).symm) fun k hk ↦ by
    have hk' := mem_nonProductiveIndices_iff.mp hk; linarith [(hsg (seq k) (hseq_mem k)).1 x hx,
      funcMirrorDescent_one_step_nonProductive hQ_comp hψ_cont hψ_sc hσ hψ_diff hx₁ (hγg_pos k hk)
        hk'.1 hk'.2.2 hx, map_sub (sg (seq k)) x (seq k), map_sub (sg (seq k)) (seq k) x]
  have htel := (sum_productive_add_nonProductive g ε seq N fun k ↦ (γ k) ^ (-(m + 1)) *
    ΔD k).trans_le (bregmanDivergence_telescope_le hψ_sc hσ.le hψ_diff hR_bd hseq_mem hγ_pos
      hγ_anti hm hN hx)
  have hgx_sub : g x - g xStar ≤ M_g * D := by
    nlinarith [(le_abs_self _).trans ((Real.norm_eq_abs _).symm ▸ (sg x).le_opNorm (x - xStar)),
      (hsg x hx).2, hD_bd x hx xStar hxStar, norm_nonneg (x - xStar), norm_nonneg (sg x),
      (hsg x hx).1 xStar hxStar, map_sub (sg x) xStar x, map_sub (sg x) x xStar]
  have htermJ : ∀ k ∈ J, (ε - M_g * D) * (γg k) ^ (-m) < (γg k) ^ (-m) * (g (seq k) - g x) :=
    fun k hk ↦ (mul_lt_mul_of_pos_left (by linarith [(mem_nonProductiveIndices_iff.mp hk).2.2,
      hgx_sub, hgStar] : ε - M_g * D < g (seq k) - g x)
      (Real.rpow_pos_of_pos (hγg_pos k hk) (-m))).trans_eq' (mul_comm _ _)
  let S : ℝ := ∑ k ∈ I, (γF k) ^ (-m)
  have hS_pos : 0 < S := Finset.sum_pos (fun k hk ↦ Real.rpow_pos_of_pos (hγF_pos k hk) _) hI_ne
  have hmul (t : ℝ) : S⁻¹ * (t + δ * S) = S⁻¹ * t + δ := by field_simp [hS_pos.ne']
  have hJsum := Finset.mul_sum J (fun k ↦ (γg k) ^ (-m)) (ε - M_g * D)
  rw [weightedAvg_sub_apply hS_pos.ne']
  refine ⟨(mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hS_pos.le)).trans_eq (hmul _),
    fun hJ_ne ↦ (mul_lt_mul_of_pos_left ?_ (inv_pos.mpr hS_pos)).trans_eq (hmul _)⟩
  · linarith [hJsum, Finset.sum_le_sum fun k hk ↦ (htermJ k hk).le]
  · linarith [hJsum, Finset.sum_lt_sum_of_nonempty hJ_ne htermJ]

/-- **Main inequality for Algorithm 2** (`theo:alg_func_cons`, non-strict form). -/
theorem funcMirrorDescent_main_ineq (hF_cont : ContinuousOn F Q) :
    let seq := funcMirrorDescentIter Q ψ F g sg γF γg ε x₁
    let I := productiveIndices g ε seq N; let J := nonProductiveIndices g ε seq N
    let γ := combinedStepSize g ε seq γF γg
    restrictedGap Q F (weightedAvg I γF m seq) ≤ (∑ k ∈ I, (γF k) ^ (-m))⁻¹ *
      (R / (γ N) ^ (m + 1) + (2 * σ)⁻¹ * ∑ k ∈ I, ‖F (seq k)‖ ^ 2 / (γF k) ^ (m - 1) +
        (2 * σ)⁻¹ * ∑ k ∈ J, ‖sg (seq k)‖ ^ 2 / (γg k) ^ (m - 1) -
        (ε - M_g * D) * ∑ k ∈ J, (γg k) ^ (-m)) + δ :=
  (restrictedGap_le_iff hQ_comp ⟨x₁, hx₁⟩ hF_cont).mpr fun _ hx ↦
    (funcMirrorDescent_pointwise_bound hQ_comp hψ_cont hψ_sc hσ hψ_diff hR_bd hD_bd hF_mono hsg
      hfeas hx₁ hγ_pos hγ_anti hm hN hI_ne hx).1

/-- **Strict main inequality for Algorithm 2** (`theo:alg_func_cons`): strict `<` whenever
`I.Nonempty` and `J.Nonempty`. -/
theorem funcMirrorDescent_main_ineq_strict (hF_cont : ContinuousOn F Q) (hJ_ne :
    (nonProductiveIndices g ε (funcMirrorDescentIter Q ψ F g sg γF γg ε x₁) N).Nonempty) :
    let seq := funcMirrorDescentIter Q ψ F g sg γF γg ε x₁
    let I := productiveIndices g ε seq N; let J := nonProductiveIndices g ε seq N
    let γ := combinedStepSize g ε seq γF γg
    restrictedGap Q F (weightedAvg I γF m seq) < (∑ k ∈ I, (γF k) ^ (-m))⁻¹ *
      (R / (γ N) ^ (m + 1) + (2 * σ)⁻¹ * ∑ k ∈ I, ‖F (seq k)‖ ^ 2 / (γF k) ^ (m - 1) +
        (2 * σ)⁻¹ * ∑ k ∈ J, ‖sg (seq k)‖ ^ 2 / (γg k) ^ (m - 1) -
        (ε - M_g * D) * ∑ k ∈ J, (γg k) ^ (-m)) + δ :=
  (restrictedGap_lt_iff hQ_comp ⟨x₁, hx₁⟩ hF_cont).mpr fun _ hx ↦
    (funcMirrorDescent_pointwise_bound hQ_comp hψ_cont hψ_sc hσ hψ_diff hR_bd hD_bd hF_mono hsg
      hfeas hx₁ hγ_pos hγ_anti hm hN hI_ne hx).2 hJ_ne

/-- **Stopping rule for Algorithm 2** (`\eqref{stop_criter1_alg2}`): under the stopping inequality
at `k = N` with `I.Nonempty`, `Gap(xHat) ≤ ε + δ` (strict `<` when `J.Nonempty`) and
`g xHat ≤ ε`. -/
theorem funcMirrorDescent_of_stopping_criterion (hF_cont : ContinuousOn F Q)
    (hg_conv : ConvexOn ℝ Q g) (hstop : let seq := funcMirrorDescentIter Q ψ F g sg γF γg ε x₁
      let I := productiveIndices g ε seq N; let J := nonProductiveIndices g ε seq N
      let γ := combinedStepSize g ε seq γF γg
      M_g * D * ∑ k ∈ I, (γF k) ^ (-m) ≥ R / (γ N) ^ (m + 1) +
        (2 * σ)⁻¹ * ∑ k ∈ I, ‖F (seq k)‖ ^ 2 / (γF k) ^ (m - 1) +
        (2 * σ)⁻¹ * ∑ k ∈ J, ‖sg (seq k)‖ ^ 2 / (γg k) ^ (m - 1) +
        (M_g * D - ε) * ∑ k ∈ Finset.Icc 1 N, (γ k) ^ (-m)) :
    let seq := funcMirrorDescentIter Q ψ F g sg γF γg ε x₁
    let I := productiveIndices g ε seq N; let J := nonProductiveIndices g ε seq N
    let xHat := weightedAvg I γF m seq
    restrictedGap Q F xHat ≤ ε + δ ∧
      (J.Nonempty → restrictedGap Q F xHat < ε + δ) ∧ g xHat ≤ ε := by
  intro seq I J xHat; let γ := combinedStepSize g ε seq γF γg
  have hγF_pos := (combinedStepSize_pos_on_I_and_J hγ_pos).1; let S : ℝ := ∑ k ∈ I, (γF k) ^ (-m)
  have hS_pos : 0 < S := Finset.sum_pos (fun k hk ↦ Real.rpow_pos_of_pos (hγF_pos k hk) _) hI_ne
  have hsplit : S + ∑ k ∈ J, (γg k) ^ (-m) = ∑ k ∈ Finset.Icc 1 N, (γ k) ^ (-m) := by
    rw [← sum_productive_add_nonProductive g ε seq N fun k ↦ (γ k) ^ (-m)]; congr 1 <;>
      refine Finset.sum_congr rfl fun k hk ↦ congrArg (· ^ (-m)) ?_
    · exact (combinedStepSize_of_le g seq γF γg (mem_productiveIndices_iff.mp hk).2.2).symm
    · exact (combinedStepSize_of_gt g seq γF γg (mem_nonProductiveIndices_iff.mp hk).2.2).symm
  dsimp only at hstop; rw [← hsplit, mul_add, sub_mul, sub_mul] at hstop
  suffices hbd : _ ≤ ε + δ from ⟨(funcMirrorDescent_main_ineq hQ_comp hψ_cont hψ_sc hσ hψ_diff
      hR_bd hD_bd hF_mono hsg hfeas hx₁ hγ_pos hγ_anti hm hN hI_ne hF_cont).trans hbd,
    fun hJ_ne ↦ (funcMirrorDescent_main_ineq_strict hQ_comp hψ_cont hψ_sc hσ hψ_diff hR_bd hD_bd
      hF_mono hsg hfeas hx₁ hγ_pos hγ_anti hm hN hI_ne hF_cont hJ_ne).trans_le hbd,
    maxConstraint_weightedAvg_le_eps hQ_comp hψ_cont hg_conv hx₁ hγF_pos m hI_ne⟩
  refine add_le_add_left ((inv_mul_le_iff₀ hS_pos).mpr ?_) δ; linarith
end MainGapBounds
end MainTheorem

/-- Mean-value upper bound for `-1 < m < 0`:
`∑ k ∈ Finset.Icc 1 N, (Real.sqrt k) ^ (m - 1) ≤ (2 / (m + 1)) * (Real.sqrt N) ^ (m + 1)`. -/
theorem sum_sqrt_rpow_sub_one_le_of_lt_zero {m : ℝ} (hm1 : -1 < m) (hm0 : m < 0) (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, (Real.sqrt k) ^ (m - 1) ≤ (2 / (m + 1)) * (Real.sqrt N) ^ (m + 1) := by
  let q : ℝ := (m + 1) / 2; have hq_pos : 0 < q := by dsimp [q]; linarith
  refine (Finset.sum_le_sum (g := fun k : ℕ ↦ ((k : ℝ) ^ q - ((k : ℝ) - 1) ^ q) / q)
    fun k hk ↦ ?_).trans_eq ?_
  · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ q)
      (fun x ↦ q * x ^ (q - 1)) (by linarith : (k : ℝ) - 1 < k) (Real.continuous_rpow_const
      hq_pos.le).continuousOn fun x hx ↦ Real.hasDerivAt_rpow_const (Or.inl (by linarith [hx.1]))
    rw [sub_sub_self, div_one] at hslope
    rw [← hslope, mul_div_cancel_left₀ _ hq_pos.ne', Real.sqrt_eq_rpow,
      ← Real.rpow_mul (Nat.cast_nonneg k), show (1 / 2 : ℝ) * (m - 1) = q - 1 by dsimp [q]; ring]
    exact Real.rpow_le_rpow_of_nonpos (by linarith [hc.1]) hc.2.le (by dsimp [q]; linarith)
  · rw [← Finset.sum_div, show Finset.Icc 1 N = Finset.Ico 1 (N + 1) by ext; simp,
      Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel, Real.sqrt_eq_rpow, div_eq_inv_mul,
      ← Real.rpow_mul (Nat.cast_nonneg N), show (1 / 2 : ℝ) * (m + 1) = q by dsimp [q]; ring,
      show q⁻¹ = 2 / (m + 1) by dsimp [q]; simp]
    congr 1; simpa [Nat.cast_add, add_comm 1, Real.zero_rpow hq_pos.ne'] using
      Finset.sum_range_sub (fun i : ℕ ↦ (i : ℝ) ^ q) N

/-- Pure analytic threshold for `\eqref{eq_nnnn}`: for `m ≥ -1, M_g > 0, R ≥ 0, σ > 0, ε > 0`,
there exists `N₀ ≥ 1` such that the contradiction inequality holds for all `N ≥ N₀`. -/
theorem exists_large_N_stepRule_ineq {m M_g R σ ε : ℝ} (hm : -1 ≤ m) (hM : 0 < M_g) (hR : 0 ≤ R)
    (hσ : 0 < σ) (hε : 0 < ε) : ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → (M_g / Real.sqrt (2 * σ)) *
      (R * (Real.sqrt N) ^ (m + 1) + ∑ k ∈ Finset.Icc 1 N, (Real.sqrt k) ^ (m - 1)) <
        ε * ∑ k ∈ Finset.Icc 1 N, (Real.sqrt k) ^ m := by
  let C : ℝ := M_g / (ε * Real.sqrt (2 * σ))
  have hs2σ := Real.sqrt_pos.mpr (by positivity : 0 < 2 * σ)
  have hC : 0 < C := by dsimp [C]; positivity
  rw [show M_g / Real.sqrt (2 * σ) = ε * C by dsimp [C]; field_simp [hε.ne', hs2σ.ne']]
  rcases eq_or_lt_of_le hm with rfl | hm_gt
  · obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((Real.sqrt 2 * C * (R + 5)) ^ 4)
    refine ⟨N₀ + 1, Nat.le_add_left 1 N₀, fun N hN ↦ ?_⟩
    have hN1 : 1 ≤ N := (Nat.le_add_left 1 N₀).trans hN; let t : ℝ := Real.sqrt (Real.sqrt N)
    have ht2 : t ^ 2 = Real.sqrt N := Real.sq_sqrt (Real.sqrt_nonneg _)
    have ht4 : t ^ 4 = (N : ℝ) := by rw [show t ^ 4 = (t ^ 2) ^ 2 by ring, ht2]; simp
    have ht_gt : Real.sqrt 2 * C * (R + 5) < t := lt_of_pow_lt_pow_left₀ 4 (Real.sqrt_nonneg _)
      (ht4 ▸ hN₀.trans_le (Nat.cast_le.mpr (by omega)))
    have hnum : R * (Real.sqrt N) ^ ((-1 : ℝ) + 1) +
        ∑ k ∈ Finset.Icc 1 N, (Real.sqrt k) ^ ((-1 : ℝ) - 1) ≤ (R + 5) * t := by
      simp_rw [neg_add_cancel, Real.rpow_zero, mul_one, show (-1 : ℝ) - 1 = -(2 : ℝ) by norm_num,
        Real.rpow_neg (Real.sqrt_nonneg _), Real.rpow_two, Real.sq_sqrt (Nat.cast_nonneg _)]
      nlinarith [sum_Icc_inv_le_one_add_log N,
        Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr hN1)),
        (show Real.log (N : ℝ) ≤ 4 * t by
          rw [← ht4, Real.log_pow]; push_cast
          linarith [Real.log_le_sub_one_of_pos (lt_trans (by positivity) ht_gt)])]
    have hden : Real.sqrt N ≤ Real.sqrt 2 * ∑ k ∈ Finset.Icc 1 N, (Real.sqrt k) ^ (-1 : ℝ) := by
      simp_rw [Real.rpow_neg_one]; nlinarith [sqrt_le_two_sqrt_two_mul_sqrt_succ_sub_one hN1,
        two_mul_sqrt_sub_le_sum_inv_sqrt N, Real.sqrt_pos.mpr zero_lt_two]
    rw [mul_assoc]
    refine mul_lt_mul_of_pos_left (lt_of_mul_lt_mul_left ?_ (Real.sqrt_nonneg 2)) hε
    nlinarith [ht2, mul_le_mul_of_nonneg_left hnum hC.le,
      mul_lt_mul_of_pos_right ht_gt (lt_trans (by positivity) ht_gt), Real.sqrt_nonneg 2]
  · obtain ⟨A₁, c₂, hA₁, hc₂, hbd⟩ : ∃ A₁ c₂ : ℝ, 0 ≤ A₁ ∧ 0 < c₂ ∧ ∀ N : ℕ, 1 ≤ N →
        R * (Real.sqrt N) ^ (m + 1) + ∑ k ∈ Finset.Icc 1 N, (Real.sqrt k) ^ (m - 1) ≤
          A₁ * (Real.sqrt N) ^ (m + 1) ∧
        c₂ * Real.sqrt N * (Real.sqrt N) ^ (m + 1) ≤ ∑ k ∈ Finset.Icc 1 N, (Real.sqrt k) ^ m := by
      rcases lt_or_ge m 0 with hm0 | hm0
      · refine ⟨R + 2 / (m + 1), 1, by positivity [show 0 < m + 1 by linarith], zero_lt_one,
          fun N hN1 ↦ ⟨by linarith [sum_sqrt_rpow_sub_one_le_of_lt_zero hm_gt hm0 N], ?_⟩⟩
        have hsN := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN1)
        refine (Finset.sum_le_sum fun k hk ↦ Real.rpow_le_rpow_of_nonpos (Real.sqrt_pos.mpr
          (Nat.cast_pos.mpr (Finset.mem_Icc.mp hk).1)) (Real.sqrt_le_sqrt (Nat.cast_le.mpr
          (Finset.mem_Icc.mp hk).2)) hm0.le).trans_eq' ?_
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, one_mul, Real.rpow_add
          hsN, Real.rpow_one, mul_left_comm, Real.mul_self_sqrt (Nat.cast_nonneg N), mul_comm]
      · exact ⟨R + 2, 2 / (m + 2), by positivity, by positivity, fun N hN1 ↦
          ⟨by linarith [sum_sqrt_rpow_sub_one_le_of_nonneg hm0 hN1],
          (two_div_add_two_mul_rpow_le_sum_sqrt_rpow hm0 N).trans_eq' (by
            rw [show m + 2 = 1 + (m + 1) by ring,
              Real.rpow_add (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN1)), Real.rpow_one]; ring)⟩⟩
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((C * A₁ / c₂) ^ 2)
    refine ⟨N₀ + 1, Nat.le_add_left 1 N₀, fun N hN ↦ ?_⟩
    have hN1 : 1 ≤ N := (Nat.le_add_left 1 N₀).trans hN
    have hlt : C * A₁ < c₂ * Real.sqrt N := (div_lt_iff₀' hc₂).mp (lt_of_pow_lt_pow_left₀ 2
      (Real.sqrt_nonneg _) ((Real.sq_sqrt (Nat.cast_nonneg N)).symm ▸ hN₀.trans_le
        (Nat.cast_le.mpr (by omega))))
    rw [mul_assoc]; refine mul_lt_mul_of_pos_left (lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (hbd N hN1).1 hC.le) (lt_of_lt_of_le ?_ (hbd N hN1).2)) hε
    rw [← mul_assoc]; exact mul_lt_mul_of_pos_right hlt
      (Real.rpow_pos_of_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN1)) _)

/-- **Remark at `N = 1`**: for `0 < ε ≤ M / √(2σ)`, `0 < σ`, and `0 ≤ R`, the reverse of
`\eqref{eq_nnnn}` holds at `N = 1`. -/
theorem remark_reverse_ineq_at_one (m : ℝ) {M R σ ε : ℝ} (hR : 0 ≤ R) (hσ : 0 < σ)
    (hε : 0 < ε) (hε_le : ε ≤ M / Real.sqrt (2 * σ)) :
    ∑ k ∈ Finset.Icc (1 : ℕ) 1, (Real.sqrt k) ^ m ≤ M / (ε * Real.sqrt (2 * σ)) *
      (R * (Real.sqrt (1 : ℕ)) ^ (m + 1) +
        ∑ k ∈ Finset.Icc (1 : ℕ) 1, (Real.sqrt k) ^ (m - 1)) := by
  simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, Real.sqrt_one, Real.one_rpow,
    mul_one]; have hs2σ := Real.sqrt_pos.mpr (by positivity : 0 < 2 * σ)
  nlinarith [(one_le_div (mul_pos hε hs2σ)).mpr ((le_div_iff₀ hs2σ).mp hε_le)]

/-- **Large-`N` nonemptiness of productive steps (`|I| ≠ 0`)**: under `γg k = √(2σ) / (M_g √k)`,
for all sufficiently large `N ≥ N₀`, Algorithm 2 performs at least one productive step. -/
theorem funcMirrorDescent_productive_nonempty_large_N {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Q : Set E} (hQ_comp : IsCompact Q) {ψ : E → ℝ} (hψ_cont : ContinuousOn ψ Q)
    {σ : ℝ} (hψ_sc : StrongConvexOn Q σ ψ) (hσ : 0 < σ)
    (hψ_diff : ∀ z ∈ Q, DifferentiableAt ℝ ψ z) {R : ℝ}
    (hR_bd : ∀ x ∈ Q, ∀ y ∈ Q, bregmanDivergence ψ x y ≤ R) (F : E → StrongDual ℝ E)
    {g : E → ℝ} {sg : E → StrongDual ℝ E} {M_g : ℝ} (hM : 0 < M_g)
    (hsg : ∀ x ∈ Q, (∀ y ∈ Q, g x + sg x (y - x) ≤ g y) ∧ ‖sg x‖ ≤ M_g)
    (hfeas : ∃ xStar ∈ Q, g xStar ≤ 0) {x₁ : E} (hx₁ : x₁ ∈ Q) (γF : ℕ → ℝ) {ε m : ℝ}
    (hε : 0 < ε) (hm : -1 ≤ m) : ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      (productiveIndices g ε
        (funcMirrorDescentIter Q ψ F g sg γF (mirrorDescentStepRule σ M_g) ε x₁) N).Nonempty := by
  obtain ⟨N₀, hN₀_ge, hN₀⟩ := exists_large_N_stepRule_ineq hm hM
    (by simpa [bregmanDivergence_self] using hR_bd x₁ hx₁ x₁ hx₁) hσ hε
  refine ⟨N₀, hN₀_ge, fun N hN ↦ ?_⟩; by_contra hI_empty; have hN1 : 1 ≤ N := hN₀_ge.trans hN
  let γg := mirrorDescentStepRule σ M_g; let seq := funcMirrorDescentIter Q ψ F g sg γF γg ε x₁
  have hnprod : ∀ k ∈ Finset.Icc 1 N, ε < g (seq k) := fun k hk ↦ lt_of_not_ge fun hle ↦ hI_empty
    ⟨k, mem_productiveIndices_iff.mpr ⟨(Finset.mem_Icc.mp hk).1, (Finset.mem_Icc.mp hk).2, hle⟩⟩
  have hseq : ∀ k, seq k ∈ Q := funcMirrorDescentIter_mem hx₁ hQ_comp hψ_cont
  obtain ⟨xStar, hxStar, hgStar⟩ := hfeas; have hγ_pos (k) (hk : k ∈ Finset.Icc 1 N) :
      0 < γg k := mirrorDescentStepRule_pos hσ hM (Finset.mem_Icc.mp hk).1
  have hsum_ub := sum_rpow_neg_step_le m σ 0
    (fun k ↦ bregmanDivergence ψ xStar (seq k) - bregmanDivergence ψ xStar (seq (k + 1)))
    (fun k ↦ g (seq k) - g xStar) (fun _ ↦ M_g ^ 2) hγ_pos (fun _ _ ↦ rfl) fun k hk ↦ by
      linarith [funcMirrorDescent_one_step_nonProductive hQ_comp hψ_cont hψ_sc hσ hψ_diff hx₁
          (hγ_pos k hk) (Finset.mem_Icc.mp hk).1 (hnprod k hk) hxStar,
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hsg (seq k) (hseq k)).2 2)
          (div_nonneg (hγ_pos k hk).le (by positivity : 0 ≤ 2 * σ)), (hsg (seq k) (hseq k)).1
          xStar hxStar, map_sub (sg (seq k)) xStar (seq k), map_sub (sg (seq k)) (seq k) xStar]
  have htel := bregmanDivergence_telescope_le hψ_sc hσ.le hψ_diff hR_bd hseq hγ_pos (fun k hk ↦
    mirrorDescentStepRule_antitone σ hM (Finset.mem_Icc.mp hk).1 (Nat.le_succ k)) hm hN1 hxStar
  let c : ℝ := Real.sqrt (2 * σ) / M_g; have hc : 0 < c := by dsimp [c]; positivity
  have hγ_inv (k : ℕ) (p : ℝ) : (γg k) ^ (-p) = c ^ (-p) * (Real.sqrt k) ^ p := by
    have hsk := Real.sqrt_nonneg k
    rw [show γg k = c / Real.sqrt k by dsimp [γg, c]; rw [mirrorDescentStepRule_apply, div_div],
      Real.div_rpow hc.le hsk, Real.rpow_neg hsk, div_inv_eq_mul]
  have hlb : c ^ (-m) * (ε * ∑ k ∈ Finset.Icc 1 N, (Real.sqrt k) ^ m) <
      ∑ k ∈ Finset.Icc 1 N, (γg k) ^ (-m) * (g (seq k) - g xStar) :=
    (Finset.sum_lt_sum_of_nonempty ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN1⟩⟩ fun k hk ↦
      mul_lt_mul_of_pos_left (by linarith [hnprod k hk, hgStar] : ε < g (seq k) - g xStar)
        (Real.rpow_pos_of_pos (hγ_pos k hk) (-m))).trans_eq' (by
      rw [mul_left_comm, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [hγ_inv k m, mul_comm])
  have hub_eq : R / (γg N) ^ (m + 1) + (2 * σ)⁻¹ * ∑ k ∈ Finset.Icc 1 N, M_g ^ 2 /
      (γg k) ^ (m - 1) = c ^ (-m) * (M_g / Real.sqrt (2 * σ) * (R * (Real.sqrt N) ^ (m + 1) +
        ∑ k ∈ Finset.Icc 1 N, (Real.sqrt k) ^ (m - 1))) := by
    have hs := Real.sqrt_pos.mpr (by positivity : 0 < 2 * σ)
    have hc1 : (2 * σ)⁻¹ * M_g ^ 2 * c = M_g / Real.sqrt (2 * σ) := by
      dsimp [c]; nth_rw 1 [← Real.sq_sqrt (by linarith : 0 ≤ 2 * σ)]; field_simp [hs.ne', hM.ne']
    rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun k hk ↦ ?_)
    · rw [div_eq_mul_inv, ← Real.rpow_neg (hγ_pos N (Finset.mem_Icc.mpr ⟨hN1, le_rfl⟩)).le,
        hγ_inv N (m + 1), show -(m + 1) = -m + -1 by ring, Real.rpow_add hc, Real.rpow_neg_one,
        show c⁻¹ = M_g / Real.sqrt (2 * σ) from inv_div _ _]; ring
    · rw [div_eq_mul_inv, ← Real.rpow_neg (hγ_pos k hk).le, hγ_inv k (m - 1),
        show -(m - 1) = -m + 1 by ring, Real.rpow_add hc, Real.rpow_one]
      linear_combination c ^ (-m) * (Real.sqrt k) ^ (m - 1) * hc1
  linarith [mul_lt_mul_of_pos_left (hN₀ N hN) (Real.rpow_pos_of_pos hc (-m))]

/-- **Joint non-vacuity witness for `funcMirrorDescent_main_ineq_strict`** on
`EuclideanSpace ℝ (Fin 2)` with `I = {2}` nonempty, `J = {1}` nonempty, `F x₁ ≠ 0`,
`xHat ∈ Q`, `g xHat ≤ ε`, and strict `<`. -/
theorem funcMirrorDescent_strict_joint_nonvacuity_witness :
    let Q : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let ψ : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
    let e₀ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0]
    let F := planarRotDual; let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0 - 1 / 2
    let sg : EuclideanSpace ℝ (Fin 2) → StrongDual ℝ _ := fun _ ↦ innerSL ℝ e₀
    let γF := mirrorDescentStepRule 1 1; let γg := mirrorDescentStepRule 1 1
    let ε : ℝ := 1 / 8; let x₁ : EuclideanSpace ℝ (Fin 2) := (3 / 4 : ℝ) • e₀
    let seq := funcMirrorDescentIter Q ψ F g sg γF γg ε x₁
    let I := productiveIndices g ε seq 2; let J := nonProductiveIndices g ε seq 2
    let γ := combinedStepSize g ε seq γF γg; let xHat := weightedAvg I γF 1 seq
    IsCompact Q ∧ Convex ℝ Q ∧ ContinuousOn ψ Q ∧ StrongConvexOn Q 1 ψ ∧
      (∀ z ∈ Q, DifferentiableAt ℝ ψ z) ∧ (∀ x ∈ Q, ∀ y ∈ Q, bregmanDivergence ψ x y ≤ 2) ∧
      (∀ x ∈ Q, ∀ y ∈ Q, ‖x - y‖ ≤ 2) ∧ ContinuousOn F Q ∧ IsDeltaMonotoneOn Q 0 F ∧
      ConvexOn ℝ Q g ∧ (∀ x ∈ Q, (∀ y ∈ Q, g x + sg x (y - x) ≤ g y) ∧ ‖sg x‖ ≤ 1) ∧
      ((0 : EuclideanSpace ℝ (Fin 2)) ∈ Q ∧ g 0 ≤ 0) ∧ x₁ ∈ Q ∧ F x₁ ≠ 0 ∧ ε < g (seq 1) ∧
      (∀ k ∈ Finset.Icc 1 2, 0 < γ k) ∧ (∀ k ∈ Finset.Icc 1 (2 - 1), γ (k + 1) ≤ γ k) ∧
      I.Nonempty ∧ J.Nonempty ∧ xHat ∈ Q ∧ g xHat ≤ ε ∧
      restrictedGap Q F xHat < (∑ k ∈ I, (γF k) ^ (-(1 : ℝ)))⁻¹ * (2 / (γ 2) ^ ((1 : ℝ) + 1) +
        (2 * (1 : ℝ))⁻¹ * ∑ k ∈ I, ‖F (seq k)‖ ^ 2 / (γF k) ^ ((1 : ℝ) - 1) +
        (2 * (1 : ℝ))⁻¹ * ∑ k ∈ J, ‖sg (seq k)‖ ^ 2 / (γg k) ^ ((1 : ℝ) - 1) -
        (ε - 1 * 2) * ∑ k ∈ J, (γg k) ^ (-(1 : ℝ))) + 0 := by
  intro Q ψ e₀ F g sg γF γg ε x₁ seq I J γ xHat
  have hQ_comp : IsCompact Q := isCompact_closedBall 0 1
  have hψ_cont : ContinuousOn ψ Q := (continuous_const.mul (continuous_norm.pow 2)).continuousOn
  have hψ_sc : StrongConvexOn Q 1 ψ :=
    Optimization.strongConvexOn_half_norm_sq (convex_closedBall 0 1)
  have hψ_diff (z) (_ : z ∈ Q) := (hasFDerivAt_half_norm_sq z).differentiableAt
  have hD_bd (x) (hx : x ∈ Q) (y) (hy : y ∈ Q) : ‖x - y‖ ≤ 2 := (norm_sub_le x y).trans
    (by linarith [show ‖x‖ ≤ 1 by simpa [Q] using hx, show ‖y‖ ≤ 1 by simpa [Q] using hy])
  have hR_bd (x) (hx : x ∈ Q) (y) (hy : y ∈ Q) : bregmanDivergence ψ x y ≤ 2 := by
    rw [bregmanDivergence_half_norm_sq]; nlinarith [hD_bd x hx y hy, norm_nonneg (x - y)]
  have hF_cont : ContinuousOn F Q := by rw [show F = _ from planarRotDual_def]; exact
    ((InnerProductSpace.toDual ℝ _).continuous.comp ((EuclideanSpace.equiv (Fin 2)
      ℝ).symm.continuous.comp (continuous_pi fun i ↦ by fin_cases i <;> fun_prop))).continuousOn
  have hF_mono : IsDeltaMonotoneOn Q 0 F := isDeltaMonotoneOn_iff.mpr fun x _ y _ ↦ by
    simp only [neg_zero, sub_apply, F, planarRotDual_apply, PiLp.sub_apply]; linarith
  have he₀ : ‖e₀‖ = 1 ∧ e₀ 0 = 1 ∧ e₀ 1 = 0 := ⟨(sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    (by rw [PiLp.norm_sq_eq_of_L2]; simp [e₀, Fin.sum_univ_two]), by simp [e₀], by simp [e₀]⟩
  have hg_conv : ConvexOn ℝ Q g := ⟨convex_closedBall 0 1, fun x _ y _ a b _ _ hab ↦ by
    simp only [g, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; nlinarith⟩
  have hsg (x) (_ : x ∈ Q) : (∀ y ∈ Q, g x + sg x (y - x) ≤ g y) ∧ ‖sg x‖ ≤ 1 :=
    ⟨fun y _ ↦ by simp [sg, PiLp.inner_apply, Fin.sum_univ_two, he₀.2.1, he₀.2.2, g],
      by rw [show sg x = innerSL ℝ e₀ from rfl, innerSL_apply_norm, he₀.1]⟩
  have h0_feas : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Q ∧ g 0 ≤ 0 := ⟨by simp [Q], by norm_num [g]⟩
  have hx₁ : x₁ ∈ Q := by simp [Q, x₁, norm_smul, he₀.1]; norm_num
  have hseq1_gt : ε < g (seq 1) := by simp [seq, g, x₁, he₀.2.1, ε]; norm_num
  have hseq2_eq : seq 2 = (3 / 4 - Real.sqrt 2 : ℝ) • e₀ := by
    have hs2 := mirrorDescentStepRule_pos zero_lt_one zero_lt_one le_rfl
    rw [show seq 2 = funcMirrorDescentIter Q ψ F g sg γF γg ε x₁ (0 + 2) from rfl,
      funcMirrorDescentIter_add_two, funcMirrorDescentStep_of_gt _ _ _ _ _ _ _ hseq1_gt]; dsimp [sg]
    refine Optimization.bregmanProx_eq_of_isMinOn hψ_sc zero_lt_one (one_div_pos.mpr hs2) ?_
      ((Optimization.isMinOn_bregmanProxObj_half_norm_sq_iff (one_div_pos.mpr hs2)).mpr ?_)
    · have := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num : (2 : ℝ) < (3 / 2) ^ 2)
      simp [Q, norm_smul, he₀.1, abs_le]; constructor <;> linarith [Real.sqrt_nonneg 2]
    · intro x _; change ‖(3 / 4 - Real.sqrt 2 : ℝ) • e₀ - (x₁ - (1 / γg 1)⁻¹ • e₀)‖ ^ 2 ≤ _
      rw [one_div, inv_inv, show γg 1 = Real.sqrt 2 by simp [γg, mirrorDescentStepRule_apply],
        show x₁ = (3 / 4 : ℝ) • e₀ from rfl, ← sub_smul, sub_self, norm_zero]; simp
  have hγ_pos (k) (hk : k ∈ Finset.Icc 1 2) : 0 < γ k := by
    dsimp [γ]; rw [combinedStepSize_def]; split_ifs <;>
      exact mirrorDescentStepRule_pos zero_lt_one zero_lt_one (Finset.mem_Icc.mp hk).1
  have hγ_anti (k) (hk : k ∈ Finset.Icc 1 (2 - 1)) : γ (k + 1) ≤ γ k := by
    dsimp [γ]; rw [combinedStepSize_def, combinedStepSize_def]; split_ifs <;>
      exact mirrorDescentStepRule_antitone 1 zero_lt_one (Finset.mem_Icc.mp hk).1 (Nat.le_succ k)
  have hI_ne : I.Nonempty := ⟨2, mem_productiveIndices_iff.mpr ⟨by omega, le_rfl, by
    rw [hseq2_eq]; simp only [g, PiLp.smul_apply, smul_eq_mul, he₀.2.1, mul_one, ε]
    linarith [Real.sqrt_one ▸ Real.sqrt_le_sqrt (by norm_num : (1 : ℝ) ≤ 2)]⟩⟩
  have hJ_ne : J.Nonempty := ⟨1, mem_nonProductiveIndices_iff.mpr ⟨le_rfl, by omega, hseq1_gt⟩⟩
  have hγF_pos := (combinedStepSize_pos_on_I_and_J hγ_pos).1
  exact ⟨hQ_comp, convex_closedBall 0 1, hψ_cont, hψ_sc, hψ_diff, hR_bd, hD_bd, hF_cont, hF_mono,
    hg_conv, hsg, h0_feas, hx₁, fun h0 ↦ absurd (DFunLike.congr_fun h0 ((EuclideanSpace.equiv
      (Fin 2) ℝ).symm ![0, 1])) (by simp [F, x₁, he₀.2.1, he₀.2.2, EuclideanSpace.equiv]),
    hseq1_gt, hγ_pos, hγ_anti, hI_ne, hJ_ne, weightedAvg_funcMirrorDescentIter_mem hQ_comp hψ_cont
      hψ_sc hx₁ hγF_pos 1 hI_ne, maxConstraint_weightedAvg_le_eps hQ_comp hψ_cont hg_conv hx₁
      hγF_pos 1 hI_ne, funcMirrorDescent_main_ineq_strict hQ_comp hψ_cont hψ_sc zero_lt_one
      hψ_diff hR_bd hD_bd hF_mono hsg ⟨0, h0_feas⟩ hx₁ hγ_pos hγ_anti (by norm_num) (by decide)
      hI_ne hF_cont hJ_ne⟩
end Papers.arxiv_2501_04034
