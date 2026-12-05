module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio López-Rivera, Pedro Pérez-Aros,
   Emilio Vilches, "A Projected Variable Smoothing for Weakly Convex Optimization and Supremum
   Functions", arXiv:2502.00525, https://arxiv.org/abs/2502.00525. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonsmoothOptimization.ExtendedWeakConvexity

import PaperLib.Analysis.Variational.DirectMethod
import PaperLib.Optimization.Minimax.SionMinimax
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact

/-!
# Moreau Envelope and Proximity Operator of Supremum of Weakly Convex Functions

Formalizes Section 5 of López-Rivera, Pérez-Aros, and Vilches
(`arXiv:2502.00525`):

- **Supremum functional and active envelope index set**: `familySup` and
  `activeEnvSet` (`\mathcal{C}_\mu^f(x)`).
- **Weak convexity preservation under pointwise suprema**: `isErealWeaklyConvex_familySup`,
  proving that `f = \sup_{c \in \mathcal{C}} f_c` is `\bar{\rho}`-weakly
  convex (`\bar{\rho} = \sup_{c \in \mathcal{C}} \rho_c`) and that the quadratically shifted
  functionals `f + (\bar{\rho}/2)‖·‖²` and `f_c + (\bar{\rho}/2)‖·‖²` belong to
  `\Gamma_0(\mathcal{H})`.
- **Moreau envelope of a supremum and attainment**:
  `moreauEnvelope_familySup_eq_iSup` and `exists_mem_activeEnvSet`, establishing
  `f_\mu(x) = \sup_{c \in \mathcal{C}} (f_c)_\mu(x)` for `\mu \in (0, 1/\bar{\rho})` when
  `\mathcal{C}` is nonempty and convex and `c \mapsto f_c(x)` is concave, and attainment when
  `\mathcal{C}` is compact and `c \mapsto f_c(x)` is upper semicontinuous.
- **Proximity operator and envelope gradient**: `proximalMap_familySup_eq`,
  `gradient_moreauEnvelope_familySup_eq`, and `exists_mem_activeEnvSet_proximalMap_eq`.

## Main declarations

- `Papers.arxiv_2502_00525.familySup`, `Papers.arxiv_2502_00525.activeEnvSet`.
- `Papers.arxiv_2502_00525.isErealWeaklyConvex_familySup`.
- `Papers.arxiv_2502_00525.moreauEnvelope_familySup_eq_iSup`,
  `Papers.arxiv_2502_00525.exists_mem_activeEnvSet`.
- `Papers.arxiv_2502_00525.proximalMap_familySup_eq`,
  `Papers.arxiv_2502_00525.gradient_moreauEnvelope_familySup_eq`,
  `Papers.arxiv_2502_00525.exists_mem_activeEnvSet_proximalMap_eq`.

## Source correspondence

- Section 5: `\label{fun_sup}` (`familySup`), `\label{sup_weakconv}`
  (`isErealWeaklyConvex_familySup`), `\label{teo_sup}` (`moreauEnvelope_familySup_eq_iSup`,
  `exists_mem_activeEnvSet`), `\label{prop_dif_env_sup}` (`activeEnvSet`,
  `proximalMap_familySup_eq`, `gradient_moreauEnvelope_familySup_eq`,
  `exists_mem_activeEnvSet_proximalMap_eq`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2502_00525

open scoped ENNReal NNReal RealInnerProductSpace Gradient
open Set Filter Topology

public section

noncomputable section

section Definitions

/-- The pointwise supremum functional `f(x) = \sup_{c \in C} f_c(x)` of an indexed family
`(f_c)_{c \in C}` of extended-real functions on `H` (Section 5). -/
def familySup {E H : Type*} (C : Set E) (f : E → H → EReal) (x : H) : EReal :=
  ⨆ c : C, f c.1 x

/-- Definitional unfolding of `familySup`. -/
theorem familySup_def {E H : Type*} (C : Set E) (f : E → H → EReal) (x : H) :
    familySup C f x = ⨆ c : C, f c.1 x := by
  rfl

/-- Evaluation simp lemma for `familySup`. -/
@[simp]
theorem familySup_apply {E H : Type*} (C : Set E) (f : E → H → EReal) (x : H) :
    familySup C f x = ⨆ c : C, f c.1 x := by
  rfl

/-- The active index set `C_\mu^f(x) = \{c \in C : f_\mu(x) = (f_c)_\mu(x)\}` attaining the
supremum of Moreau envelopes at `x` (Section 5). -/
def activeEnvSet {E H : Type*} [NormedAddCommGroup H]
    (C : Set E) (f : E → H → EReal) (μ : ℝ≥0) (x : H) : Set E :=
  {c ∈ C | TauCeti.moreauEnvelope (familySup C f) μ x = TauCeti.moreauEnvelope (f c) μ x}

/-- Definitional unfolding of `activeEnvSet`. -/
theorem activeEnvSet_def {E H : Type*} [NormedAddCommGroup H]
    (C : Set E) (f : E → H → EReal) (μ : ℝ≥0) (x : H) :
    activeEnvSet C f μ x =
      {c ∈ C | TauCeti.moreauEnvelope (familySup C f) μ x = TauCeti.moreauEnvelope (f c) μ x} := by
  rfl

/-- Membership characterization of `activeEnvSet`. -/
@[simp]
theorem mem_activeEnvSet_iff {E H : Type*} [NormedAddCommGroup H]
    {C : Set E} {f : E → H → EReal} {μ : ℝ≥0} {x : H} {c : E} :
    c ∈ activeEnvSet C f μ x ↔
      c ∈ C ∧ TauCeti.moreauEnvelope (familySup C f) μ x = TauCeti.moreauEnvelope (f c) μ x := by
  rfl

end Definitions

/-! ### Private `EReal`, simplex, convexity, and coercivity helpers -/

private lemma le_familySup {E H : Type*} {C : Set E} (f : E → H → EReal)
    {c : E} (hc : c ∈ C) (x : H) :
    f c x ≤ familySup C f x :=
  le_iSup (fun d : C ↦ f d.1 x) ⟨c, hc⟩

private lemma ereal_coe_mul_le_coe_mul {a : ℝ} (ha : 0 ≤ a) {u v : EReal} (huv : u ≤ v) :
    (a : EReal) * u ≤ (a : EReal) * v := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp
  · exact mul_le_mul_of_nonneg_left huv (EReal.coe_nonneg.2 ha_pos.le)

private lemma ereal_coe_finset_sum {ι : Type*} (s : Finset ι) (u : ι → ℝ) :
    ((∑ i ∈ s, u i : ℝ) : EReal) = ∑ i ∈ s, (u i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]

private lemma ereal_coe_mul_add {r : ℝ} (hr : 0 ≤ r) {x y : EReal} (hx : x ≠ ⊥) (hy : y ≠ ⊥) :
    (r : EReal) * (x + y) = (r : EReal) * x + (r : EReal) * y := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp
  · cases x with
    | bot => exact absurd rfl hx
    | top =>
      cases y with
      | bot => exact absurd rfl hy
      | top => simp [EReal.coe_mul_top_of_pos hr_pos]
      | coe b =>
        rw [EReal.top_add_coe, EReal.coe_mul_top_of_pos hr_pos,
          EReal.top_add_of_ne_bot (by rw [← EReal.coe_mul]; exact EReal.coe_ne_bot _)]
    | coe a =>
      cases y with
      | bot => exact absurd rfl hy
      | top =>
        rw [EReal.coe_add_top, EReal.coe_mul_top_of_pos hr_pos,
          EReal.add_top_of_ne_bot (by rw [← EReal.coe_mul]; exact EReal.coe_ne_bot _)]
      | coe b =>
        simp only [← EReal.coe_add, ← EReal.coe_mul, EReal.coe_eq_coe_iff]; ring

private lemma ereal_finset_sum_ne_bot {ι : Type*} (s : Finset ι) (u : ι → EReal)
    (hu : ∀ i ∈ s, u i ≠ ⊥) : ∑ i ∈ s, u i ≠ ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have ha_nb := hu a (Finset.mem_insert_self a s)
    have hs_nb := ih fun i hi ↦ hu i (Finset.mem_insert_of_mem hi)
    cases hu1 : u a with
    | bot => exact absurd hu1 ha_nb
    | _ =>
      cases hu2 : ∑ i ∈ s, u i with
      | bot => exact absurd hu2 hs_nb
      | _ => simp

private lemma ereal_coe_mul_finset_sum {ι : Type*} {r : ℝ} (hr : 0 ≤ r)
    (s : Finset ι) (u : ι → EReal) (hu : ∀ i ∈ s, u i ≠ ⊥) :
    (r : EReal) * (∑ i ∈ s, u i) = ∑ i ∈ s, (r : EReal) * u i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      ereal_coe_mul_add hr (hu a (Finset.mem_insert_self a s))
        (ereal_finset_sum_ne_bot s u fun i hi ↦ hu i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hu i (Finset.mem_insert_of_mem hi)]

private def simplexSet (m : ℕ) : Set (Fin m → ℝ) :=
  {w : Fin m → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}

private lemma simplexSet_nonempty (m : ℕ) [NeZero m] : (simplexSet m).Nonempty :=
  ⟨Pi.single 0 1,
    fun j ↦ by by_cases hj : j = 0 <;> simp [hj],
    by simp⟩

private lemma convex_simplexSet (m : ℕ) : Convex ℝ (simplexSet m) := by
  rintro w₁ ⟨hw₁_nn, hw₁_sum⟩ w₂ ⟨hw₂_nn, hw₂_sum⟩ a b ha hb hab
  refine ⟨fun i ↦ ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hw₁_nn i)) (mul_nonneg hb (hw₂_nn i))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hw₁_sum, hw₂_sum]
    linarith

private lemma isCompact_simplexSet (m : ℕ) : IsCompact (simplexSet m) := by
  have hsub : simplexSet m ⊆ Set.pi univ (fun _ : Fin m ↦ Icc (0 : ℝ) 1) := by
    intro w ⟨hw_nn, hw_sum⟩ i _
    refine ⟨hw_nn i, ?_⟩
    rw [← hw_sum]
    exact Finset.single_le_sum (fun j _ ↦ hw_nn j) (Finset.mem_univ i)
  have hclosed : IsClosed (simplexSet m) := by
    have heq : simplexSet m =
        (⋂ i : Fin m, {w : Fin m → ℝ | 0 ≤ w i}) ∩ {w : Fin m → ℝ | ∑ i, w i = 1} := by
      ext w; simp [simplexSet]
    rw [heq]
    refine IsClosed.inter
      (isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i))
      (isClosed_eq ?_ continuous_const)
    induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
    | empty => simp [continuous_const]
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (continuous_apply a).add ih
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hclosed hsub

private def erealAddCoeOrderIso (q : ℝ) : EReal ≃o EReal where
  toFun z := z + (q : EReal)
  invFun z := z + ((-q : ℝ) : EReal)
  left_inv z := by
    dsimp only
    rw [add_assoc, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero, add_zero]
  right_inv z := by
    dsimp only
    rw [add_assoc, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero, add_zero]
  map_rel_iff' := by
    intro a b
    refine ⟨fun h ↦ ?_, fun h ↦ add_le_add_left h (q : EReal)⟩
    have h' := add_le_add_left h ((-q : ℝ) : EReal)
    change a + (q : EReal) + ((-q : ℝ) : EReal) ≤ b + (q : EReal) + ((-q : ℝ) : EReal) at h'
    rwa [add_assoc, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero, add_zero,
      add_assoc, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero, add_zero] at h'

private lemma ereal_iSup_add_coe {ι : Type*} (u : ι → EReal) (q : ℝ) :
    (⨆ i, u i) + (q : EReal) = ⨆ i, (u i + (q : EReal)) :=
  (erealAddCoeOrderIso q).map_iSup u

private lemma ereal_coe_add_comb {a b q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    {u v : EReal} (hu : u ≠ ⊥) (hv : v ≠ ⊥) :
    (a : EReal) * (u + (q : EReal)) + (b : EReal) * (v + (q : EReal)) =
      (a : EReal) * u + (b : EReal) * v + (q : EReal) := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1
    simp
  · rcases eq_or_lt_of_le hb with rfl | hb_pos
    · have ha1 : a = 1 := by linarith
      subst ha1
      simp
    · cases u with
      | bot => exact absurd rfl hu
      | top =>
        have hbv : (b : EReal) * v ≠ ⊥ := by
          cases v with
          | bot => exact absurd rfl hv
          | top => rw [EReal.coe_mul_top_of_pos hb_pos]; exact top_ne_bot
          | coe rv => rw [← EReal.coe_mul]; exact EReal.coe_ne_bot _
        have hbvq : (b : EReal) * (v + (q : EReal)) ≠ ⊥ := by
          cases v with
          | bot => exact absurd rfl hv
          | top =>
            rw [EReal.top_add_coe, EReal.coe_mul_top_of_pos hb_pos]; exact top_ne_bot
          | coe rv =>
            rw [← EReal.coe_add, ← EReal.coe_mul]; exact EReal.coe_ne_bot _
        rw [EReal.top_add_coe, EReal.coe_mul_top_of_pos ha_pos, EReal.top_add_of_ne_bot hbvq,
          EReal.top_add_of_ne_bot hbv, EReal.top_add_coe]
      | coe ru =>
        cases v with
        | bot => exact absurd rfl hv
        | top =>
          have hau : (a : EReal) * (ru : EReal) ≠ ⊥ := by
            rw [← EReal.coe_mul]; exact EReal.coe_ne_bot _
          have hauq : (a : EReal) * ((ru : EReal) + (q : EReal)) ≠ ⊥ := by
            rw [← EReal.coe_add, ← EReal.coe_mul]; exact EReal.coe_ne_bot _
          rw [EReal.top_add_coe, EReal.coe_mul_top_of_pos hb_pos, EReal.add_top_of_ne_bot hauq,
            EReal.add_top_of_ne_bot hau, EReal.top_add_coe]
        | coe rv =>
          simp only [← EReal.coe_add, ← EReal.coe_mul, EReal.coe_eq_coe_iff]
          linear_combination q * hab

private lemma finset_sum_coe_mul_le_of_concaveOn {ι E : Type*} [AddCommGroup E] [Module ℝ E]
    {C : Set E} (hC : Convex ℝ C) {g : E → EReal} (hg_bot : ∀ c ∈ C, g c ≠ ⊥)
    (hg_conc : ∀ c₁ ∈ C, ∀ c₂ ∈ C, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      (a : EReal) * g c₁ + (b : EReal) * g c₂ ≤ g (a • c₁ + b • c₂)) :
    ∀ (s : Finset ι) (w : ι → ℝ) (z : ι → E),
      (∀ i ∈ s, 0 ≤ w i) → (∀ i ∈ s, z i ∈ C) → ∑ i ∈ s, w i = 1 →
      (∑ i ∈ s, (w i : EReal) * g (z i)) ≤ g (∑ i ∈ s, w i • z i) := by
  classical
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro w z _ _ hw1
    simp at hw1
  | @insert a s ha_not_mem ih =>
    intro w z hw_nn hz_mem hw1
    rw [Finset.sum_insert ha_not_mem, Finset.sum_insert ha_not_mem]
    rw [Finset.sum_insert ha_not_mem] at hw1
    set rem : ℝ := ∑ i ∈ s, w i
    have hrem_nn : 0 ≤ rem := Finset.sum_nonneg fun i hi ↦ hw_nn i (Finset.mem_insert_of_mem hi)
    rcases eq_or_lt_of_le hrem_nn with hrem0 | hrem_pos
    · have hw_zero : ∀ i ∈ s, w i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i hi ↦ hw_nn i (Finset.mem_insert_of_mem hi)).1
          hrem0.symm
      have hwa : w a = 1 := by linarith
      have hsum_zero : (∑ i ∈ s, (w i : EReal) * g (z i)) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by simp [hw_zero i hi]
      have hvec_zero : (∑ i ∈ s, w i • z i) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by simp [hw_zero i hi]
      rw [hwa, hsum_zero, hvec_zero, add_zero, add_zero, one_smul, EReal.coe_one, one_mul]
    · set w' : ι → ℝ := fun i ↦ w i / rem
      have hw'_nn : ∀ i ∈ s, 0 ≤ w' i := fun i hi ↦
        div_nonneg (hw_nn i (Finset.mem_insert_of_mem hi)) hrem_pos.le
      have hw'_sum : ∑ i ∈ s, w' i = 1 := by
        simp only [w', ← Finset.sum_div]
        exact div_self hrem_pos.ne'
      have hz_sum_mem : (∑ i ∈ s, w' i • z i) ∈ C :=
        hC.sum_mem hw'_nn hw'_sum fun i hi ↦ hz_mem i (Finset.mem_insert_of_mem hi)
      have h_ih := ih w' z hw'_nn (fun i hi ↦ hz_mem i (Finset.mem_insert_of_mem hi)) hw'_sum
      have h_scale : (∑ i ∈ s, (w i : EReal) * g (z i)) =
          (rem : EReal) * (∑ i ∈ s, (w' i : EReal) * g (z i)) := by
        rw [ereal_coe_mul_finset_sum hrem_pos.le s (fun i ↦ (w' i : EReal) * g (z i))]
        · refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hwi : (w i : EReal) = (rem : EReal) * (w' i : EReal) := by
            rw [← EReal.coe_mul, EReal.coe_eq_coe_iff]
            simp only [w']
            field_simp
          rw [hwi, mul_assoc]
        · intro i hi
          have hgi := hg_bot (z i) (hz_mem i (Finset.mem_insert_of_mem hi))
          rcases eq_or_lt_of_le (hw'_nn i hi) with hw0 | hw_pos
          · rw [← hw0]; simp
          · cases hgz : g (z i) with
            | bot => exact absurd hgz hgi
            | top => rw [EReal.coe_mul_top_of_pos hw_pos]; exact top_ne_bot
            | coe rv => rw [← EReal.coe_mul]; exact EReal.coe_ne_bot _
      have h_vec : (∑ i ∈ s, w i • z i) = rem • (∑ i ∈ s, w' i • z i) := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [w', smul_smul]
        congr 1
        field_simp
      rw [h_scale, h_vec]
      have hmul_ih := ereal_coe_mul_le_coe_mul hrem_pos.le h_ih
      refine (add_le_add_right hmul_ih _).trans ?_
      exact hg_conc (z a) (hz_mem a (Finset.mem_insert_self a s))
        (∑ i ∈ s, w' i • z i) hz_sum_mem (w a) rem
        (hw_nn a (Finset.mem_insert_self a s)) hrem_pos.le hw1

private lemma inGamma0_data {H : Type*} [AddCommMonoid H] [SMul ℝ H] [TopologicalSpace H]
    {ψ : H → EReal} (hψ : VariationalAnalysis.InGamma0 ψ) :
    TauCeti.IsProper ψ ∧ Convex ℝ {p : H × ℝ | ψ p.1 ≤ (p.2 : EReal)} ∧
      LowerSemicontinuous ψ :=
  ⟨TauCeti.isProper_iff.2 ⟨hψ.ne_bot, hψ.exists_ne_top⟩,
    hψ.convex_epigraph, hψ.lowerSemicontinuous⟩

private lemma quad_shift_convexOn {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {τ : ℝ≥0} (hτ : 0 < τ) (xTilde : H) :
    ConvexOn ℝ univ (fun y : H ↦ ‖y - xTilde‖ ^ 2 / (2 * (τ : ℝ))) := by
  have hwc : NonsmoothOptimization.IsWeaklyConvex 0
      (fun y : H ↦ ‖y - xTilde‖ ^ 2 / (2 * (τ : ℝ))) := by
    rw [NonsmoothOptimization.isWeaklyConvex_iff]
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul, zero_div, zero_mul, add_zero]
    have hτ' : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
    have hlin : (a • x + b • y) - xTilde = a • (x - xTilde) + b • (y - xTilde) := by
      calc (a • x + b • y) - xTilde
          = (a • x + b • y) - (a + b) • xTilde := by rw [hab, one_smul]
        _ = a • (x - xTilde) + b • (y - xTilde) := by module
    have hsq : ‖(a • x + b • y) - xTilde‖ ^ 2 ≤ a * ‖x - xTilde‖ ^ 2 + b * ‖y - xTilde‖ ^ 2 := by
      rw [hlin, norm_add_sq_real, norm_smul, norm_smul,
        Real.norm_of_nonneg ha, Real.norm_of_nonneg hb, mul_pow, mul_pow,
        real_inner_smul_left, real_inner_smul_right]
      have hcs := real_inner_le_norm (x - xTilde) (y - xTilde)
      have h2ab : 2 * (a * (b * ⟪x - xTilde, y - xTilde⟫)) ≤
          a * b * (‖x - xTilde‖ ^ 2 + ‖y - xTilde‖ ^ 2) := by
        nlinarith [mul_nonneg ha hb, sq_nonneg (‖x - xTilde‖ - ‖y - xTilde‖)]
      have ha_eq : a ^ 2 * ‖x - xTilde‖ ^ 2 + a * b * ‖x - xTilde‖ ^ 2 =
          a * ‖x - xTilde‖ ^ 2 := by
        calc a ^ 2 * ‖x - xTilde‖ ^ 2 + a * b * ‖x - xTilde‖ ^ 2
            = (a + b) * (a * ‖x - xTilde‖ ^ 2) := by ring
          _ = a * ‖x - xTilde‖ ^ 2 := by rw [hab, one_mul]
      have hb_eq : b ^ 2 * ‖y - xTilde‖ ^ 2 + a * b * ‖y - xTilde‖ ^ 2 =
          b * ‖y - xTilde‖ ^ 2 := by
        calc b ^ 2 * ‖y - xTilde‖ ^ 2 + a * b * ‖y - xTilde‖ ^ 2
            = (a + b) * (b * ‖y - xTilde‖ ^ 2) := by ring
          _ = b * ‖y - xTilde‖ ^ 2 := by rw [hab, one_mul]
      linarith
    have hden : 0 < 2 * (τ : ℝ) := by positivity
    rw [div_le_iff₀ hden]
    calc ‖(a • x + b • y) - xTilde‖ ^ 2
        ≤ a * ‖x - xTilde‖ ^ 2 + b * ‖y - xTilde‖ ^ 2 := hsq
      _ = (a * (‖x - xTilde‖ ^ 2 / (2 * (τ : ℝ))) +
            b * (‖y - xTilde‖ ^ 2 / (2 * (τ : ℝ)))) * (2 * (τ : ℝ)) := by field_simp
  have h0 := NonsmoothOptimization.isWeaklyConvex_iff.1 hwc
  simpa using h0

private lemma convex_epigraph_add_quad {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ψ : H → EReal} (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ (p.2 : EReal)})
    {τ : ℝ≥0} (hτ : 0 < τ) (xTilde : H) :
    Convex ℝ {p : H × ℝ |
      ψ p.1 + ((‖p.1 - xTilde‖ ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal) ≤ (p.2 : EReal)} := by
  have hq := (quad_shift_convexOn hτ xTilde).2
  rintro ⟨x₁, r₁⟩ h₁ ⟨x₂, r₂⟩ h₂ a b ha hb hab
  simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at h₁ h₂ ⊢
  set q₁ : ℝ := ‖x₁ - xTilde‖ ^ 2 / (2 * (τ : ℝ))
  set q₂ : ℝ := ‖x₂ - xTilde‖ ^ 2 / (2 * (τ : ℝ))
  have h₁' : (x₁, r₁ - q₁) ∈ {p : H × ℝ | ψ p.1 ≤ (p.2 : EReal)} := by
    simp only [mem_ofPred_eq]
    have hsub := add_le_add_left h₁ ((-q₁ : ℝ) : EReal)
    rwa [add_assoc, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero, add_zero,
      ← EReal.coe_add, ← sub_eq_add_neg] at hsub
  have h₂' : (x₂, r₂ - q₂) ∈ {p : H × ℝ | ψ p.1 ≤ (p.2 : EReal)} := by
    simp only [mem_ofPred_eq]
    have hsub := add_le_add_left h₂ ((-q₂ : ℝ) : EReal)
    rwa [add_assoc, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero, add_zero,
      ← EReal.coe_add, ← sub_eq_add_neg] at hsub
  have hm := hconv h₁' h₂' ha hb hab
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mem_ofPred_eq] at hm
  have hq_le := hq (mem_univ x₁) (mem_univ x₂) ha hb hab
  simp only [smul_eq_mul] at hq_le
  have hsum : a * (r₁ - q₁) + b * (r₂ - q₂) +
      ‖a • x₁ + b • x₂ - xTilde‖ ^ 2 / (2 * (τ : ℝ)) ≤ a * r₁ + b * r₂ := by
    dsimp only [q₁, q₂] at hq_le ⊢
    linarith
  calc ψ (a • x₁ + b • x₂) +
        ((‖a • x₁ + b • x₂ - xTilde‖ ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal)
      ≤ ((a * (r₁ - q₁) + b * (r₂ - q₂) : ℝ) : EReal) +
          ((‖a • x₁ + b • x₂ - xTilde‖ ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal) :=
        add_le_add_left hm _
    _ = ((a * (r₁ - q₁) + b * (r₂ - q₂) +
          ‖a • x₁ + b • x₂ - xTilde‖ ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal) := by
        rw [← EReal.coe_add]
    _ ≤ ((a * r₁ + b * r₂ : ℝ) : EReal) := EReal.coe_le_coe_iff.2 hsum

private lemma lowerSemicontinuous_add_quad {H : Type*} [NormedAddCommGroup H]
    {ψ : H → EReal} (hprop : TauCeti.IsProper ψ) (hlsc : LowerSemicontinuous ψ)
    {τ : ℝ≥0} (xTilde : H) :
    LowerSemicontinuous
      (fun y : H ↦ ψ y + ((‖y - xTilde‖ ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal)) := by
  have hcont : Continuous (fun y : H ↦ ((‖y - xTilde‖ ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal)) :=
    continuous_coe_real_ereal.comp
      ((((continuous_id.sub continuous_const).norm).pow 2).div_const _)
  exact hlsc.add' hcont.lowerSemicontinuous fun y ↦
    EReal.continuousAt_add (.inr (EReal.coe_ne_bot _)) (.inl (hprop.ne_bot y))

private lemma sublevel_closed_convex_bounded {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {ψ : H → EReal}
    (hψ : VariationalAnalysis.InGamma0 ψ) {τ : ℝ≥0} (hτ : 0 < τ) (xTilde : H) (α : ℝ) :
    let S : Set H :=
      {y : H | ψ y + ((‖y - xTilde‖ ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal) ≤ (α : EReal)}
    IsClosed S ∧ Convex ℝ S ∧ Bornology.IsBounded S := by
  intro S
  obtain ⟨hprop, hconv, hlsc⟩ := inGamma0_data hψ
  have hS_closed : IsClosed S :=
    (lowerSemicontinuous_iff_isClosed_preimage.1 (lowerSemicontinuous_add_quad hprop hlsc xTilde))
      (α : EReal)
  have hS_conv : Convex ℝ S := by
    have hepi := convex_epigraph_add_quad hconv hτ xTilde
    intro y₁ hy₁ y₂ hy₂ a b ha hb hab
    have hm := hepi (x := (y₁, α)) hy₁ (y := (y₂, α)) hy₂ ha hb hab
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mem_ofPred_eq] at hm ⊢
    rwa [show a * α + b * α = α by linear_combination α * hab] at hm
  have hS_bdd : Bornology.IsBounded S := by
    set τ₄ : ℝ≥0 := 4 * τ
    have hτ₄ : 0 < τ₄ := by positivity
    set M : ℝ := TauCeti.moreauEnvelope ψ τ₄ xTilde
    rw [Metric.isBounded_iff_subset_closedBall xTilde]
    refine ⟨Real.sqrt (max 0 (8 * (τ : ℝ) * (α - M))), fun y hy ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hle := TauCeti.moreauYosida_le ψ τ₄ (edist_ne_top xTilde y)
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ₄, dist_eq_norm, norm_sub_rev xTilde y,
      ← TauCeti.coe_moreauEnvelope_eq_moreauYosida hprop hconv hlsc hτ₄ xTilde] at hle
    have hy' : ψ y + ((‖y - xTilde‖ ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal) ≤ (α : EReal) := hy
    have hfin : ψ y ≠ ⊤ := by
      intro htop
      rw [htop, EReal.top_add_coe] at hy'
      exact EReal.coe_ne_top α (top_le_iff.1 hy')
    rw [← EReal.coe_toReal hfin (hprop.ne_bot y), ← EReal.coe_add, EReal.coe_le_coe_iff] at hle hy'
    have hτ' : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
    have hτ₄_coe : 2 * (τ₄ : ℝ) = 8 * (τ : ℝ) := by
      simp only [τ₄, NNReal.coe_mul, NNReal.coe_ofNat]; ring
    rw [hτ₄_coe] at hle
    have h1 : ‖y - xTilde‖ ^ 2 / (2 * (τ : ℝ)) - ‖y - xTilde‖ ^ 2 / (8 * (τ : ℝ)) ≤ α - M := by
      linarith
    have h2 : ‖y - xTilde‖ ^ 2 / (2 * (τ : ℝ)) - ‖y - xTilde‖ ^ 2 / (8 * (τ : ℝ)) =
        3 * (‖y - xTilde‖ ^ 2 / (8 * (τ : ℝ))) := by field_simp; ring
    have h3 : ‖y - xTilde‖ ^ 2 / (8 * (τ : ℝ)) ≤ α - M := by
      have hpos : 0 ≤ ‖y - xTilde‖ ^ 2 / (8 * (τ : ℝ)) := div_nonneg (sq_nonneg _) (by positivity)
      linarith
    have hsq_le : ‖y - xTilde‖ ^ 2 ≤ 8 * (τ : ℝ) * (α - M) :=
      ((div_le_iff₀ (by positivity : (0 : ℝ) < 8 * (τ : ℝ))).1 h3).trans_eq (mul_comm _ _)
    exact Real.le_sqrt_of_sq_le (hsq_le.trans (le_max_right _ _))
  exact ⟨hS_closed, hS_conv, hS_bdd⟩

/-! ### Weak convexity of the pointwise supremum -/

section WeakConvexitySup

variable {E H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Weak convexity of the pointwise supremum** (Section 5):
if `(f_c)_{c \in C}` is a nonempty family of proper lower semicontinuous `\rho_c`-weakly convex
functionals with `\rho_c \ge 0`, `\bar{\rho} = \sup_{c \in C} \rho_c < +\infty`, and
`f = \sup_{c \in C} f_c` proper, then `\bar{\rho} \ge 0`, `f` is lower semicontinuous and
`\bar{\rho}`-weakly convex, and both `f + (\bar{\rho}/2)‖·‖²` and `f_c + (\bar{\rho}/2)‖·‖²`
(`c \in C`) belong to `\Gamma_0(H)`. -/
theorem isErealWeaklyConvex_familySup
    {C : Set E} (hC_ne : C.Nonempty) {f : E → H → EReal} {ρ : E → ℝ}
    (hρ_nonneg : ∀ c ∈ C, 0 ≤ ρ c)
    (hprop_c : ∀ c ∈ C, TauCeti.IsProper (f c))
    (hlsc : ∀ c ∈ C, LowerSemicontinuous (f c))
    (hwc : ∀ c ∈ C, NonsmoothOptimization.IsErealWeaklyConvex (ρ c) (f c))
    (hprop : TauCeti.IsProper (familySup C f))
    (hbdd : BddAbove (ρ '' C)) :
    let ρBar := sSup (ρ '' C)
    0 ≤ ρBar ∧
      LowerSemicontinuous (familySup C f) ∧
      NonsmoothOptimization.IsErealWeaklyConvex ρBar (familySup C f) ∧
      VariationalAnalysis.InGamma0
        (fun x ↦ familySup C f x + (((ρBar / 2) * ‖x‖ ^ 2 : ℝ) : EReal)) ∧
      ∀ c ∈ C, VariationalAnalysis.InGamma0
        (fun x ↦ f c x + (((ρBar / 2) * ‖x‖ ^ 2 : ℝ) : EReal)) := by
  intro ρBar
  obtain ⟨c₀, hc₀⟩ := hC_ne
  have hρBar_nonneg : 0 ≤ ρBar :=
    (hρ_nonneg c₀ hc₀).trans (le_csSup hbdd ⟨c₀, hc₀, rfl⟩)
  have hf_lsc : LowerSemicontinuous (familySup C f) :=
    lowerSemicontinuous_iSup fun c : C ↦ hlsc c.1 c.2
  have hwc_bar : ∀ c ∈ C, NonsmoothOptimization.IsErealWeaklyConvex ρBar (f c) :=
    fun c hc ↦ (hwc c hc).mono (le_csSup hbdd ⟨c, hc, rfl⟩)
  have hf_wc : NonsmoothOptimization.IsErealWeaklyConvex ρBar (familySup C f) := by
    rw [NonsmoothOptimization.isErealWeaklyConvex_iff]
    intro x y a b ha hb hab
    rw [familySup_apply]
    refine iSup_le fun c ↦ ?_
    have hc := (hwc_bar c.1 c.2) x (mem_univ x) y (mem_univ y) a b ha hb hab
    refine hc.trans (add_le_add (add_le_add ?_ ?_) le_rfl)
    · exact ereal_coe_mul_le_coe_mul ha (le_familySup f c.2 x)
    · exact ereal_coe_mul_le_coe_mul hb (le_familySup f c.2 y)
  exact ⟨hρBar_nonneg, hf_lsc, hf_wc,
    NonsmoothOptimization.inGamma0_add_half_norm_sq hprop hf_lsc hf_wc,
    fun c hc ↦ NonsmoothOptimization.inGamma0_add_half_norm_sq (hprop_c c hc) (hlsc c hc)
      (hwc_bar c hc)⟩

end WeakConvexitySup

/-! ### Private convex minimax duality for Moreau envelopes -/

section ConvexMinimax

private lemma exists_finset_sublevel_cover {E H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {C : Set E} (hC_ne : C.Nonempty) {r : E → H → EReal}
    (hr_gamma : ∀ c ∈ C, VariationalAnalysis.InGamma0 (r c))
    {h : H → EReal} (hh_gamma : VariationalAnalysis.InGamma0 h)
    (hh_eq : ∀ y : H, h y = ⨆ c : C, r c.1 y)
    {τ : ℝ≥0} (hτ : 0 < τ) (xTilde : H)
    {α : ℝ} (hα : α < TauCeti.moreauEnvelope h τ xTilde) :
    ∃ s : Finset C, s.Nonempty ∧ ∀ y : H,
      ∃ c ∈ s, (α : EReal) ≤ r c.1 y + ((‖y - xTilde‖ ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal) := by
  classical
  obtain ⟨c₀, hc₀⟩ := hC_ne
  let S : C → Set H := fun c ↦
    {y : H | r c.1 y + ((‖y - xTilde‖ ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal) ≤ (α : EReal)}
  let K : C → Set (WeakSpace ℝ H) := fun c ↦ toWeakSpace ℝ H '' S c
  have hK_comp : ∀ c : C, IsCompact (K c) := fun c ↦ by
    obtain ⟨hcl, hcv, hbd⟩ := sublevel_closed_convex_bounded (hr_gamma c.1 c.2) hτ xTilde α
    exact TauCeti.isCompact_toWeakSpace_of_isClosed_of_convex_of_isBounded
      TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace hcl hcv hbd
  have hinter : (⋂ c : C, K c) = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro w hw
    rw [mem_iInter] at hw
    set y : H := (toWeakSpace ℝ H).symm w
    have hy_all : ∀ c : C,
        r c.1 y + ((‖y - xTilde‖ ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal) ≤ (α : EReal) := by
      intro c
      obtain ⟨y', hy', hyw⟩ := hw c
      have hy_eq : y' = y := by
        simpa only [y, LinearEquiv.symm_apply_apply] using congrArg (toWeakSpace ℝ H).symm hyw
      rwa [hy_eq] at hy'
    have hh_le : h y + ((‖y - xTilde‖ ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal) ≤ (α : EReal) := by
      rw [hh_eq y, ereal_iSup_add_coe]
      exact iSup_le hy_all
    obtain ⟨hh_prop, hh_conv, hh_lsc⟩ := inGamma0_data (ψ := h) hh_gamma
    have hmy := TauCeti.moreauYosida_le h τ (edist_ne_top xTilde y)
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ, dist_eq_norm, norm_sub_rev xTilde y,
      ← TauCeti.coe_moreauEnvelope_eq_moreauYosida hh_prop hh_conv hh_lsc hτ xTilde] at hmy
    exact not_le_of_gt hα (EReal.coe_le_coe_iff.1 (hmy.trans hh_le))
  have hdisj : Disjoint (K ⟨c₀, hc₀⟩) (⋂ c : C, K c) :=
    Set.disjoint_iff_inter_eq_empty.2 (by rw [hinter, inter_empty])
  obtain ⟨t, ht⟩ := (hK_comp ⟨c₀, hc₀⟩).elim_finite_subfamily_closed K
    (fun c ↦ (hK_comp c).isClosed) hdisj
  let i₀ : C := ⟨c₀, hc₀⟩
  refine ⟨insert i₀ t, ⟨i₀, Finset.mem_insert_self i₀ t⟩, fun y ↦ ?_⟩
  have hnot_mem : toWeakSpace ℝ H y ∉ K i₀ ∩ ⋂ c ∈ t, K c := by
    rw [Set.disjoint_iff_inter_eq_empty.1 ht]; exact notMem_empty _
  simp only [mem_inter_iff, mem_iInter, not_and, not_forall] at hnot_mem
  by_cases h0 : toWeakSpace ℝ H y ∈ K i₀
  · obtain ⟨c, hct, hnot_c⟩ := hnot_mem h0
    refine ⟨c, Finset.mem_insert_of_mem hct, le_of_not_ge fun hle ↦ hnot_c ⟨y, hle, rfl⟩⟩
  · exact ⟨i₀, Finset.mem_insert_self i₀ t, le_of_not_ge fun hle ↦ h0 ⟨y, hle, rfl⟩⟩

private lemma exists_nat_moreauEnvelope_cover {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {m : ℕ} [NeZero m]
    {r : Fin m → H → EReal} (hr_gamma : ∀ i, VariationalAnalysis.InGamma0 (r i))
    {τ : ℝ≥0} (hτ : 0 < τ) (xTilde : H) {α : ℝ}
    (hcover : ∀ y : H,
      ∃ i : Fin m, (α : EReal) < r i y + ((‖y - xTilde‖ ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal)) :
    ∃ k : ℕ, ∀ y : H, ∃ i : Fin m,
      α ≤ TauCeti.moreauEnvelope (r i) ⟨(τ : ℝ) / ((k : ℝ) + 1), by positivity⟩ y +
        ‖y - xTilde‖ ^ 2 / (2 * (τ : ℝ)) := by
  by_contra! hbad
  have hτ' : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  let δ : ℕ → ℝ≥0 := fun k ↦ ⟨(τ : ℝ) / ((k : ℝ) + 1), by positivity⟩
  have hδ_pos : ∀ k : ℕ, 0 < δ k := fun k ↦ by
    change (0 : ℝ) < (τ : ℝ) / ((k : ℝ) + 1)
    positivity
  choose y hy using hbad
  let z : ℕ → Fin m → H := fun k i ↦ TauCeti.proximalMap (r i) (δ k) (y k)
  let M : Fin m → ℝ := fun i ↦ TauCeti.moreauEnvelope (r i) (4 * τ) xTilde
  have hτ₄ : 0 < (4 : ℝ≥0) * τ := by positivity
  have hest : ∀ (k : ℕ) (i : Fin m),
      ‖y k - xTilde‖ ^ 2 / (4 * (τ : ℝ)) +
        ((2 * (k : ℝ) + 1) / (4 * (τ : ℝ))) * ‖y k - z k i‖ ^ 2 ≤ α - M i := by
    intro k i
    obtain ⟨hprop_i, hconv_i, hlsc_i⟩ := inGamma0_data (ψ := r i) (hr_gamma i)
    have henv_eq := TauCeti.moreauEnvelope_eq_toReal_add_div hprop_i hconv_i hlsc_i (hδ_pos k) (y k)
    have hle_M := TauCeti.moreauEnvelope_le_toReal_add_div hprop_i hconv_i hlsc_i hτ₄ xTilde
      (TauCeti.apply_proximalMap_ne_top hprop_i hconv_i hlsc_i (hδ_pos k) (y k))
    have hyi := (hy k i).le
    have htri : ‖xTilde - z k i‖ ^ 2 ≤ 2 * ‖y k - xTilde‖ ^ 2 + 2 * ‖y k - z k i‖ ^ 2 := by
      have hsub : xTilde - z k i = (y k - z k i) - (y k - xTilde) := by abel
      have hnorm : ‖xTilde - z k i‖ ≤ ‖y k - xTilde‖ + ‖y k - z k i‖ := by
        rw [hsub]; exact (norm_sub_le _ _).trans_eq (add_comm _ _)
      nlinarith [norm_nonneg (xTilde - z k i), norm_nonneg (y k - xTilde),
        norm_nonneg (y k - z k i), sq_nonneg (‖y k - xTilde‖ - ‖y k - z k i‖)]
    have hM_coe : 2 * ((4 * τ : ℝ≥0) : ℝ) = 8 * (τ : ℝ) := by
      simp only [NNReal.coe_mul, NNReal.coe_ofNat]; ring
    rw [hM_coe] at hle_M
    have hδ_div : ‖y k - z k i‖ ^ 2 / (2 * (δ k : ℝ)) =
        ((k : ℝ) + 1) / (2 * (τ : ℝ)) * ‖y k - z k i‖ ^ 2 := by
      have hδ_coe : (δ k : ℝ) = (τ : ℝ) / ((k : ℝ) + 1) := rfl
      rw [hδ_coe]
      field_simp
    have hquad_split : ‖xTilde - z k i‖ ^ 2 / (8 * (τ : ℝ)) ≤
        ‖y k - xTilde‖ ^ 2 / (4 * (τ : ℝ)) + ‖y k - z k i‖ ^ 2 / (4 * (τ : ℝ)) := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 8 * (τ : ℝ))]
      calc ‖xTilde - z k i‖ ^ 2
          ≤ 2 * ‖y k - xTilde‖ ^ 2 + 2 * ‖y k - z k i‖ ^ 2 := htri
        _ = (‖y k - xTilde‖ ^ 2 / (4 * (τ : ℝ)) + ‖y k - z k i‖ ^ 2 / (4 * (τ : ℝ))) *
              (8 * (τ : ℝ)) := by field_simp; ring
    have hdiff_id : (‖y k - xTilde‖ ^ 2 / (2 * (τ : ℝ)) +
          ((k : ℝ) + 1) / (2 * (τ : ℝ)) * ‖y k - z k i‖ ^ 2) -
        (‖y k - xTilde‖ ^ 2 / (4 * (τ : ℝ)) + ‖y k - z k i‖ ^ 2 / (4 * (τ : ℝ))) =
        ‖y k - xTilde‖ ^ 2 / (4 * (τ : ℝ)) +
          ((2 * (k : ℝ) + 1) / (4 * (τ : ℝ))) * ‖y k - z k i‖ ^ 2 := by
      field_simp; ring
    dsimp only [M, z] at hle_M henv_eq hδ_div ⊢
    linarith
  have hy_bdd : Bornology.IsBounded (Set.range y) := by
    rw [Metric.isBounded_iff_subset_closedBall xTilde]
    refine ⟨Real.sqrt (max 0 (4 * (τ : ℝ) * (α - M 0))), ?_⟩
    rintro _ ⟨k, rfl⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    have h0 := hest k 0
    have hnonneg : 0 ≤ ((2 * (k : ℝ) + 1) / (4 * (τ : ℝ))) * ‖y k - z k 0‖ ^ 2 := by positivity
    have hsq : ‖y k - xTilde‖ ^ 2 ≤ 4 * (τ : ℝ) * (α - M 0) := by
      rw [← div_le_iff₀' (by positivity : (0 : ℝ) < 4 * (τ : ℝ))]
      linarith
    exact Real.le_sqrt_of_sq_le (hsq.trans (le_max_right _ _))
  have hz_diff_zero : ∀ i : Fin m, Tendsto (fun k ↦ y k - z k i) atTop (𝓝 0) := by
    intro i
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hupper : Tendsto (fun k : ℕ ↦ 4 * (τ : ℝ) * max 0 (α - M i) / (2 * (k : ℝ) + 1))
        atTop (𝓝 0) := by
      have hden : Tendsto (fun k : ℕ ↦ 2 * (k : ℝ) + 1) atTop atTop :=
        tendsto_atTop_add_const_right atTop 1
          (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity))
      exact tendsto_const_nhds.div_atTop hden
    have hsq_lim : Tendsto (fun k ↦ ‖y k - z k i‖ ^ 2) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
        (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
      have hk := hest k i
      have h1 : 0 ≤ ‖y k - xTilde‖ ^ 2 / (4 * (τ : ℝ)) := by positivity
      have h2 : ((2 * (k : ℝ) + 1) / (4 * (τ : ℝ))) * ‖y k - z k i‖ ^ 2 ≤
          max 0 (α - M i) := (by linarith : _ ≤ α - M i).trans (le_max_right _ _)
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (k : ℝ) + 1)]
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (τ : ℝ))] at h2
      linarith
    have hnorm_lim := hsq_lim.sqrt
    simpa [Real.sqrt_sq (norm_nonneg _)] using hnorm_lim
  obtain ⟨yStar, σ, hσ_mono, hσ_lim⟩ :=
    TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure
      (TauCeti.isCompact_closure_toWeakSpace_of_isBounded
        TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace hy_bdd)
      (fun k ↦ mem_range_self k)
  have h_all_i : ∀ i : Fin m,
      r i yStar + ((‖yStar - xTilde‖ ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal) ≤ (α : EReal) := by
    intro i
    obtain ⟨hprop_i, hconv_i, hlsc_i⟩ := inGamma0_data (ψ := r i) (hr_gamma i)
    have hz_weak : Tendsto (fun n ↦ toWeakSpace ℝ H (z (σ n) i)) atTop
        (𝓝 (toWeakSpace ℝ H yStar)) := by
      have hdiff_w : Tendsto (fun n ↦ toWeakSpace ℝ H (y (σ n) - z (σ n) i)) atTop (𝓝 0) := by
        change Tendsto (fun n ↦ (toWeakSpaceCLM ℝ H) (y (σ n) - z (σ n) i)) atTop (𝓝 0)
        simpa only [Function.comp_def, map_zero] using
          ((toWeakSpaceCLM ℝ H).continuous.tendsto 0).comp
            ((hz_diff_zero i).comp hσ_mono.tendsto_atTop)
      simpa only [map_sub, sub_sub_cancel, sub_zero] using hσ_lim.sub hdiff_w
    have hq_lsc : LowerSemicontinuous
        (fun u : H ↦ ((‖u - xTilde‖ ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal)) :=
      (continuous_coe_real_ereal.comp
        ((((continuous_id.sub continuous_const).norm).pow 2).div_const _)).lowerSemicontinuous
    have hq_conv : Convex ℝ {p : H × ℝ |
        ((‖p.1 - xTilde‖ ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal) ≤ (p.2 : EReal)} := by
      have hq0 := (quad_shift_convexOn hτ xTilde).2
      rintro ⟨x₁, r₁⟩ h₁ ⟨x₂, r₂⟩ h₂ a b ha hb hab
      simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul,
        EReal.coe_le_coe_iff] at h₁ h₂ ⊢
      have hq' := hq0 (mem_univ x₁) (mem_univ x₂) ha hb hab
      simp only [smul_eq_mul] at hq'
      nlinarith
    have hr_liminf : r i yStar ≤ liminf (fun n ↦ r i (z (σ n) i)) atTop :=
      (TauCeti.isWeakSeqLowerSemicontinuous_iff.1
        (hlsc_i.isWeakSeqLowerSemicontinuous_of_convex_epigraph hconv_i)) hz_weak
    have hq_liminf : ((‖yStar - xTilde‖ ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal) ≤
        liminf (fun n ↦ ((‖y (σ n) - xTilde‖ ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal)) atTop :=
      (TauCeti.isWeakSeqLowerSemicontinuous_iff.1
        (hq_lsc.isWeakSeqLowerSemicontinuous_of_convex_epigraph hq_conv)) hσ_lim
    set qStar : ℝ := ‖yStar - xTilde‖ ^ 2 / (2 * (τ : ℝ))
    by_contra! hgt
    have hgt' : ((α - qStar : ℝ) : EReal) < r i yStar := by
      have hsub := (erealAddCoeOrderIso (-qStar)).lt_iff_lt.2 hgt
      change (α : EReal) + ((-qStar : ℝ) : EReal) <
        r i yStar + (qStar : EReal) + ((-qStar : ℝ) : EReal) at hsub
      rwa [add_assoc, ← EReal.coe_add qStar (-qStar), add_neg_cancel, EReal.coe_zero, add_zero,
        ← EReal.coe_add, ← sub_eq_add_neg] at hsub
    have hex_eps : ∃ ε : ℝ, 0 < ε ∧ ((α - qStar + ε : ℝ) : EReal) < r i yStar := by
      cases hri : r i yStar with
      | bot => exact absurd (hri ▸ hgt') (not_lt_of_ge bot_le)
      | top => exact ⟨1, zero_lt_one, EReal.coe_lt_top _⟩
      | coe v =>
        rw [hri, EReal.coe_lt_coe_iff] at hgt'
        refine ⟨(v - (α - qStar)) / 2, by linarith, ?_⟩
        rw [EReal.coe_lt_coe_iff]; linarith
    obtain ⟨ε, hε, hgt_eps⟩ := hex_eps
    have hev1 : ∀ᶠ n in atTop, ((α - qStar + ε : ℝ) : EReal) < r i (z (σ n) i) :=
      eventually_lt_of_lt_liminf (hgt_eps.trans_le hr_liminf)
    have hev2 : ∀ᶠ n in atTop,
        ((qStar - ε : ℝ) : EReal) < ((‖y (σ n) - xTilde‖ ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal) :=
      eventually_lt_of_lt_liminf
        ((EReal.coe_lt_coe_iff.2 (sub_lt_self qStar hε)).trans_le hq_liminf)
    obtain ⟨n, hn1, hn2⟩ := (hev1.and hev2).exists
    have hsum_gt : (α : EReal) <
        r i (z (σ n) i) + ((‖y (σ n) - xTilde‖ ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal) := by
      have hadd := EReal.add_lt_add hn1 hn2
      rwa [← EReal.coe_add, show α - qStar + ε + (qStar - ε) = α by ring] at hadd
    have hle_α : r i (z (σ n) i) + ((‖y (σ n) - xTilde‖ ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal) ≤
        (α : EReal) := by
      have h_en := (hy (σ n) i).le
      rw [TauCeti.moreauEnvelope_eq_toReal_add_div hprop_i hconv_i hlsc_i (hδ_pos (σ n)) (y (σ n))]
        at h_en
      have h_nn : 0 ≤ ‖y (σ n) - z (σ n) i‖ ^ 2 / (2 * (δ (σ n) : ℝ)) := by positivity
      have h_le_real : (r i (z (σ n) i)).toReal + ‖y (σ n) - xTilde‖ ^ 2 / (2 * (τ : ℝ)) ≤ α := by
        dsimp only [z] at h_en ⊢; linarith
      rw [← EReal.coe_toReal (TauCeti.apply_proximalMap_ne_top hprop_i hconv_i hlsc_i
        (hδ_pos (σ n)) (y (σ n))) (hprop_i.ne_bot _), ← EReal.coe_add, EReal.coe_le_coe_iff]
      exact h_le_real
    exact not_lt_of_ge hle_α hsum_gt
  obtain ⟨i, hi⟩ := hcover yStar
  exact not_lt_of_ge (h_all_i i) hi

private lemma exists_le_moreauEnvelope_of_finite_cover {E H : Type*}
    [AddCommGroup E] [Module ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {C : Set E} (hC_conv : Convex ℝ C) {r : E → H → EReal}
    (hr_gamma : ∀ c ∈ C, VariationalAnalysis.InGamma0 (r c))
    (hr_conc : ∀ y : H, ∀ c₁ ∈ C, ∀ c₂ ∈ C, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      (a : EReal) * r c₁ y + (b : EReal) * r c₂ y ≤ r (a • c₁ + b • c₂) y)
    {τ : ℝ≥0} (hτ : 0 < τ) (xTilde : H) {α : ℝ}
    {m : ℕ} [NeZero m] (c : Fin m → C) (δ : ℝ≥0) (hδ : 0 < δ)
    (hcov_δ : ∀ y : H, ∃ i : Fin m,
      α ≤ TauCeti.moreauEnvelope (r (c i).1) δ y + ‖y - xTilde‖ ^ 2 / (2 * (τ : ℝ))) :
    ∃ cStar ∈ C, α ≤ TauCeti.moreauEnvelope (r cStar) τ xTilde := by
  let g : Fin m → H → ℝ := fun i y ↦
    TauCeti.moreauEnvelope (r (c i).1) δ y + ‖y - xTilde‖ ^ 2 / (2 * (τ : ℝ))
  have hg_conv : ∀ i : Fin m, ConvexOn ℝ univ (g i) := fun i ↦ by
    obtain ⟨hp, hc, hl⟩ := inGamma0_data (ψ := r (c i).1) (hr_gamma (c i).1 (c i).2)
    exact (TauCeti.convexOn_moreauEnvelope hp hc hl hδ).add (quad_shift_convexOn hτ xTilde)
  have hg_cont : ∀ i : Fin m, Continuous (g i) := fun i ↦ by
    obtain ⟨hp, hc, hl⟩ := inGamma0_data (ψ := r (c i).1) (hr_gamma (c i).1 (c i).2)
    exact (TauCeti.differentiable_moreauEnvelope hp hc hl hδ).continuous.add
      ((((continuous_id.sub continuous_const).norm).pow 2).div_const _)
  let L : WeakSpace ℝ H → (Fin m → ℝ) → ℝ := fun w lam ↦
    ∑ i : Fin m, lam i * g i ((toWeakSpace ℝ H).symm w)
  have hlsc_w : ∀ lam ∈ simplexSet m,
      LowerSemicontinuousOn (fun w : WeakSpace ℝ H ↦ L w lam) univ := by
    intro lam hlam
    let ψ : H → ℝ := fun y ↦ ∑ i : Fin m, lam i * g i y
    have hψ_conv : ConvexOn ℝ univ ψ := by
      refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
      simp only [ψ, smul_eq_mul, Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hgi := (hg_conv i).2 (mem_univ x) (mem_univ y) ha hb hab
      simp only [smul_eq_mul] at hgi
      nlinarith [hlam.1 i]
    have hψ_cont : Continuous ψ := by
      dsimp only [ψ]
      induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
      | empty => simp [continuous_const]
      | @insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact (continuous_const.mul (hg_cont a)).add ih
    have hψ_epi : Convex ℝ {p : H × ℝ | ((ψ p.1 : ℝ) : EReal) ≤ (p.2 : EReal)} := by
      rintro ⟨x₁, r₁⟩ h₁ ⟨x₂, r₂⟩ h₂ a b ha hb hab
      simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul,
        EReal.coe_le_coe_iff] at h₁ h₂ ⊢
      have hc := hψ_conv.2 (mem_univ x₁) (mem_univ x₂) ha hb hab
      simp only [smul_eq_mul] at hc
      nlinarith
    have hψ_wlsc : LowerSemicontinuous
        (fun w : WeakSpace ℝ H ↦ ((ψ ((toWeakSpace ℝ H).symm w) : ℝ) : EReal)) :=
      (TauCeti.lowerSemicontinuous_iff_weakSpace_of_convex_epigraph hψ_epi).1
        (continuous_coe_real_ereal.comp hψ_cont).lowerSemicontinuous
    have hL_lsc : LowerSemicontinuous (fun w : WeakSpace ℝ H ↦ L w lam) := by
      rw [lowerSemicontinuous_iff_isClosed_preimage]
      intro b
      have heq : (fun w : WeakSpace ℝ H ↦ L w lam) ⁻¹' Iic b =
          (fun w : WeakSpace ℝ H ↦ ((ψ ((toWeakSpace ℝ H).symm w) : ℝ) : EReal)) ⁻¹'
            Iic (b : EReal) := by
        ext w; simp [L, ψ]
      rw [heq]
      exact (lowerSemicontinuous_iff_isClosed_preimage.1 hψ_wlsc) (b : EReal)
    exact hL_lsc.lowerSemicontinuousOn univ
  have hqconv_w : ∀ lam ∈ simplexSet m,
      QuasiconvexOn ℝ univ (fun w : WeakSpace ℝ H ↦ L w lam) := by
    intro lam hlam
    refine ConvexOn.quasiconvexOn ⟨convex_univ, fun w₁ _ w₂ _ a b ha hb hab ↦ ?_⟩
    simp only [L, smul_eq_mul, Finset.mul_sum, map_add, map_smul]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hgi := (hg_conv i).2 (mem_univ ((toWeakSpace ℝ H).symm w₁))
      (mem_univ ((toWeakSpace ℝ H).symm w₂)) ha hb hab
    simp only [smul_eq_mul] at hgi
    nlinarith [hlam.1 i]
  have husc_lam : ∀ w ∈ univ,
      UpperSemicontinuousOn (fun lam : Fin m → ℝ ↦ L w lam) (simplexSet m) := by
    intro w _
    have hcont : Continuous (fun lam : Fin m → ℝ ↦ L w lam) := by
      dsimp only [L]
      induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
      | empty => simp [continuous_const]
      | @insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact ((continuous_apply a).mul continuous_const).add ih
    rw [upperSemicontinuousOn_iff_preimage_Ici]
    intro b
    exact ⟨(fun lam : Fin m → ℝ ↦ L w lam) ⁻¹' Ici b, isClosed_Ici.preimage hcont, rfl⟩
  have hqconc_lam : ∀ w ∈ univ,
      QuasiconcaveOn ℝ (simplexSet m) (fun lam : Fin m → ℝ ↦ L w lam) := by
    intro w _
    refine ConcaveOn.quasiconcaveOn ⟨convex_simplexSet m, fun l₁ _ l₂ _ a b ha hb hab ↦ ?_⟩
    simp only [L, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    linarith
  have hminimax_ge : (α : EReal) ≤
      ⨅ w ∈ (univ : Set (WeakSpace ℝ H)), ⨆ lam ∈ simplexSet m, (L w lam : EReal) := by
    refine le_iInf₂ fun w _ ↦ ?_
    obtain ⟨i₀, hi₀⟩ := hcov_δ ((toWeakSpace ℝ H).symm w)
    have hmem_single : Pi.single i₀ (1 : ℝ) ∈ simplexSet m :=
      ⟨fun j ↦ by by_cases hj : j = i₀ <;> simp [hj], by simp⟩
    refine le_iSup₂_of_le (Pi.single i₀ (1 : ℝ)) hmem_single (EReal.coe_le_coe_iff.2 ?_)
    have hval : L w (Pi.single i₀ (1 : ℝ)) = g i₀ ((toWeakSpace ℝ H).symm w) := by
      simp [L, Pi.single_apply]
    rwa [hval]
  obtain ⟨lamStar, hlamStar, hforall_w⟩ :=
    Optimization.exists_forall_le_of_le_iInf_iSup
      (simplexSet_nonempty m) (convex_simplexSet m) (isCompact_simplexSet m)
      hlsc_w hqconv_w husc_lam hqconc_lam hminimax_ge
  let cStar : E := ∑ i : Fin m, lamStar i • (c i).1
  have hcStar_mem : cStar ∈ C :=
    hC_conv.sum_mem (fun i _ ↦ hlamStar.1 i) hlamStar.2 (fun i _ ↦ (c i).2)
  refine ⟨cStar, hcStar_mem, ?_⟩
  have hpointwise : ∀ y : H,
      (α : EReal) ≤ r cStar y + ((‖y - xTilde‖ ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal) := by
    intro y
    have hy_real := hforall_w (toWeakSpace ℝ H y) (mem_univ _)
    simp only [L, LinearEquiv.symm_apply_apply] at hy_real
    have hy_ereal : (α : EReal) ≤ ∑ i : Fin m,
        (lamStar i : EReal) * (r (c i).1 y + ((‖y - xTilde‖ ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal)) := by
      refine (EReal.coe_le_coe_iff.2 hy_real).trans ?_
      rw [ereal_coe_finset_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [EReal.coe_mul]
      refine ereal_coe_mul_le_coe_mul (hlamStar.1 i) ?_
      obtain ⟨hp_i, hc_i, hl_i⟩ := inGamma0_data (ψ := r (c i).1) (hr_gamma (c i).1 (c i).2)
      have hmy := TauCeti.moreauYosida_le (r (c i).1) δ (edist_ne_top y y)
      rw [edist_self, zero_pow two_ne_zero, ENNReal.zero_div, EReal.coe_ennreal_zero, add_zero,
        ← TauCeti.coe_moreauEnvelope_eq_moreauYosida hp_i hc_i hl_i hδ y] at hmy
      rw [EReal.coe_add]
      exact add_le_add_left hmy _
    have hconc_sum := finset_sum_coe_mul_le_of_concaveOn hC_conv
      (fun d hd ↦ (hr_gamma d hd).ne_bot y) (hr_conc y)
      Finset.univ lamStar (fun i ↦ (c i).1)
      (fun i _ ↦ hlamStar.1 i) (fun i _ ↦ (c i).2) hlamStar.2
    have hshift_sum : (∑ i : Fin m,
        (lamStar i : EReal) *
          (r (c i).1 y + ((‖y - xTilde‖ ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal))) =
        (∑ i : Fin m, (lamStar i : EReal) * r (c i).1 y) +
          ((‖y - xTilde‖ ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal) := by
      set q : ℝ := ‖y - xTilde‖ ^ 2 / (2 * (τ : ℝ))
      have hq_nn : 0 ≤ q := by unfold q; positivity
      calc (∑ i : Fin m, (lamStar i : EReal) * (r (c i).1 y + (q : EReal)))
          = (∑ i : Fin m, ((lamStar i : EReal) * r (c i).1 y +
              (lamStar i : EReal) * (q : EReal))) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            cases hri : r (c i).1 y with
            | bot => exact absurd hri ((hr_gamma (c i).1 (c i).2).ne_bot y)
            | top =>
              rcases eq_or_lt_of_le (hlamStar.1 i) with h0 | hpos
              · simp [← h0]
              · rw [EReal.top_add_coe, EReal.coe_mul_top_of_pos hpos,
                  EReal.top_add_of_ne_bot (by rw [← EReal.coe_mul]; exact EReal.coe_ne_bot _)]
            | coe v =>
              simp only [← EReal.coe_add, ← EReal.coe_mul, EReal.coe_eq_coe_iff]; ring
        _ = (∑ i : Fin m, (lamStar i : EReal) * r (c i).1 y) +
              (∑ i : Fin m, (lamStar i : EReal) * (q : EReal)) := Finset.sum_add_distrib
        _ = (∑ i : Fin m, (lamStar i : EReal) * r (c i).1 y) + (q : EReal) := by
            congr 1
            simp_rw [mul_comm ((lamStar _ : ℝ) : EReal) (q : EReal)]
            rw [← ereal_coe_mul_finset_sum hq_nn Finset.univ (fun i ↦ (lamStar i : EReal))
              (fun _ _ ↦ EReal.coe_ne_bot _), ← ereal_coe_finset_sum, hlamStar.2,
              EReal.coe_one, mul_one]
    rw [hshift_sum] at hy_ereal
    exact hy_ereal.trans (add_le_add_left hconc_sum _)
  obtain ⟨hp_s, hc_s, hl_s⟩ := inGamma0_data (ψ := r cStar) (hr_gamma cStar hcStar_mem)
  rw [← EReal.coe_le_coe_iff,
    TauCeti.coe_moreauEnvelope_eq_moreauYosida hp_s hc_s hl_s hτ xTilde,
    TauCeti.moreauYosida_eq_iInf]
  refine le_iInf fun y ↦ ?_
  rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ, dist_eq_norm, norm_sub_rev xTilde y]
  exact hpointwise y

private lemma convex_moreauEnvelope_familySup_le {E H : Type*}
    [AddCommGroup E] [Module ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {C : Set E} (hC_ne : C.Nonempty) (hC_conv : Convex ℝ C) {r : E → H → EReal}
    (hr_gamma : ∀ c ∈ C, VariationalAnalysis.InGamma0 (r c))
    (hr_conc : ∀ y : H, ∀ c₁ ∈ C, ∀ c₂ ∈ C, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      (a : EReal) * r c₁ y + (b : EReal) * r c₂ y ≤ r (a • c₁ + b • c₂) y)
    {h : H → EReal} (hh_gamma : VariationalAnalysis.InGamma0 h)
    (hh_eq : ∀ y : H, h y = ⨆ c : C, r c.1 y)
    {τ : ℝ≥0} (hτ : 0 < τ) (xTilde : H)
    (hbdd_env : BddAbove (Set.range fun c : C ↦ TauCeti.moreauEnvelope (r c.1) τ xTilde)) :
    TauCeti.moreauEnvelope h τ xTilde ≤ ⨆ c : C, TauCeti.moreauEnvelope (r c.1) τ xTilde := by
  refine le_of_forall_lt fun α hα ↦ ?_
  set α' : ℝ := (α + TauCeti.moreauEnvelope h τ xTilde) / 2
  set α'' : ℝ := (α' + TauCeti.moreauEnvelope h τ xTilde) / 2
  have hα_lt : α < α' := by dsimp only [α']; linarith
  have hα'_lt_α'' : α' < α'' := by dsimp only [α', α'']; linarith
  have hα''_lt : α'' < TauCeti.moreauEnvelope h τ xTilde := by dsimp only [α', α'']; linarith
  obtain ⟨s, hs_ne, hcov⟩ :=
    exists_finset_sublevel_cover hC_ne hr_gamma hh_gamma hh_eq hτ xTilde hα''_lt
  have hm_pos : 0 < s.card := Finset.card_pos.2 hs_ne
  have : NeZero s.card := ⟨hm_pos.ne'⟩
  let e : Fin s.card ≃ s := ((Fintype.equivFin s).trans (finCongr (Fintype.card_coe s))).symm
  let c : Fin s.card → C := fun i ↦ (e i).1
  have hcov' : ∀ y : H, ∃ i : Fin s.card,
      (α' : EReal) < r (c i).1 y + ((‖y - xTilde‖ ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal) := by
    intro y
    obtain ⟨d, hds, hd_le⟩ := hcov y
    refine ⟨e.symm ⟨d, hds⟩, (EReal.coe_lt_coe_iff.2 hα'_lt_α'').trans_le ?_⟩
    simpa [c] using hd_le
  obtain ⟨k, hcov_k⟩ := exists_nat_moreauEnvelope_cover (fun i ↦ hr_gamma (c i).1 (c i).2)
    hτ xTilde hcov'
  let δ : ℝ≥0 := ⟨(τ : ℝ) / ((k : ℝ) + 1), by positivity⟩
  have hδ : 0 < δ := by
    change (0 : ℝ) < (τ : ℝ) / ((k : ℝ) + 1)
    positivity
  obtain ⟨cStar, hcStar, hα'_le⟩ := exists_le_moreauEnvelope_of_finite_cover hC_conv hr_gamma
    hr_conc hτ xTilde c δ hδ hcov_k
  exact lt_of_lt_of_le (hα_lt.trans_le hα'_le) (le_ciSup hbdd_env ⟨cStar, hcStar⟩)

end ConvexMinimax

/-! ### Moreau envelope and proximity operator of supremum functions -/

section SupremumMoreauAndProx

variable {E H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Moreau envelope of a supremum of weakly convex functions** (Section 5):
under the hypotheses of `isErealWeaklyConvex_familySup`, if `C` is convex and `c \mapsto f_c(x)` is
concave on `C` for every `x \in H`, then for every `\mu > 0` with `\bar{\rho} \mu < 1` and every
`x \in H`, the family `((f_c)_\mu(x))_{c \in C}` is bounded above and
`f_\mu(x) = \sup_{c \in C} (f_c)_\mu(x)`. -/
theorem moreauEnvelope_familySup_eq_iSup [AddCommGroup E] [Module ℝ E]
    {C : Set E} (hC_ne : C.Nonempty) (hC_conv : Convex ℝ C)
    {f : E → H → EReal} {ρ : E → ℝ}
    (hρ_nonneg : ∀ c ∈ C, 0 ≤ ρ c)
    (hprop_c : ∀ c ∈ C, TauCeti.IsProper (f c))
    (hlsc : ∀ c ∈ C, LowerSemicontinuous (f c))
    (hwc : ∀ c ∈ C, NonsmoothOptimization.IsErealWeaklyConvex (ρ c) (f c))
    (hprop : TauCeti.IsProper (familySup C f))
    (hbdd : BddAbove (ρ '' C))
    (hconc : ∀ x : H, ∀ c₁ ∈ C, ∀ c₂ ∈ C, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      (a : EReal) * f c₁ x + (b : EReal) * f c₂ x ≤ f (a • c₁ + b • c₂) x)
    {μ : ℝ≥0} (hμ : 0 < μ) (hρμ : sSup (ρ '' C) * (μ : ℝ) < 1) (x : H) :
    TauCeti.moreauEnvelope (familySup C f) μ x =
      (⨆ c : C, TauCeti.moreauEnvelope (f c.1) μ x) ∧
      BddAbove (Set.range fun c : C ↦ TauCeti.moreauEnvelope (f c.1) μ x) := by
  set ρBar := sSup (ρ '' C)
  obtain ⟨_, hf_lsc, hf_wc, hh_gamma, hr_gamma⟩ :=
    isErealWeaklyConvex_familySup hC_ne hρ_nonneg hprop_c hlsc hwc hprop hbdd
  have hwc_bar : ∀ c ∈ C, NonsmoothOptimization.IsErealWeaklyConvex ρBar (f c) :=
    fun c hc ↦ (hwc c hc).mono (le_csSup hbdd ⟨c, hc, rfl⟩)
  have h1ρμ : 0 < 1 - ρBar * (μ : ℝ) := sub_pos.2 hρμ
  have h_le_sup : ∀ c : C,
      TauCeti.moreauEnvelope (f c.1) μ x ≤ TauCeti.moreauEnvelope (familySup C f) μ x := by
    intro c
    have hmy_mono := TauCeti.moreauYosida_mono (fun z ↦ le_familySup f c.2 z) μ x
    rw [← NonsmoothOptimization.coe_moreauEnvelope_eq_moreauYosida_of_isErealWeaklyConvex
        (hprop_c c.1 c.2) (hlsc c.1 c.2) (hwc_bar c.1 c.2) hμ h1ρμ x,
      ← NonsmoothOptimization.coe_moreauEnvelope_eq_moreauYosida_of_isErealWeaklyConvex
        hprop hf_lsc hf_wc hμ h1ρμ x, EReal.coe_le_coe_iff] at hmy_mono
    exact hmy_mono
  have hbdd_f : BddAbove (Set.range fun c : C ↦ TauCeti.moreauEnvelope (f c.1) μ x) :=
    ⟨TauCeti.moreauEnvelope (familySup C f) μ x, by rintro _ ⟨c, rfl⟩; exact h_le_sup c⟩
  have : Nonempty C := hC_ne.to_subtype
  have h_ge : (⨆ c : C, TauCeti.moreauEnvelope (f c.1) μ x) ≤
      TauCeti.moreauEnvelope (familySup C f) μ x :=
    ciSup_le h_le_sup
  let r : E → H → EReal := fun c y ↦ f c y + (((ρBar / 2) * ‖y‖ ^ 2 : ℝ) : EReal)
  let h : H → EReal := fun y ↦ familySup C f y + (((ρBar / 2) * ‖y‖ ^ 2 : ℝ) : EReal)
  have hh_eq : ∀ y : H, h y = ⨆ c : C, r c.1 y := fun y ↦ by
    dsimp only [h, r]
    rw [familySup_apply, ereal_iSup_add_coe]
  have hr_conc : ∀ y : H, ∀ c₁ ∈ C, ∀ c₂ ∈ C, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      (a : EReal) * r c₁ y + (b : EReal) * r c₂ y ≤ r (a • c₁ + b • c₂) y := by
    intro y c₁ hc₁ c₂ hc₂ a b ha hb hab
    dsimp only [r]
    rw [ereal_coe_add_comb ha hb hab ((hprop_c c₁ hc₁).ne_bot y) ((hprop_c c₂ hc₂).ne_bot y)]
    exact add_le_add_left (hconc y c₁ hc₁ c₂ hc₂ a b ha hb hab) _
  set τ : ℝ≥0 := Real.toNNReal ((μ : ℝ) / (1 - ρBar * (μ : ℝ)))
  have hτ : 0 < τ := Real.toNNReal_pos.2 (div_pos (NNReal.coe_pos.2 hμ) h1ρμ)
  set xTilde : H := (1 - ρBar * (μ : ℝ))⁻¹ • x
  set shift : ℝ := ρBar / (2 * (1 - ρBar * (μ : ℝ))) * ‖x‖ ^ 2
  have hbdd_r : BddAbove (Set.range fun c : C ↦ TauCeti.moreauEnvelope (r c.1) τ xTilde) := by
    refine ⟨TauCeti.moreauEnvelope (familySup C f) μ x + shift, ?_⟩
    rintro _ ⟨c, rfl⟩
    have hsh := NonsmoothOptimization.moreauEnvelope_eq_shifted_weak_ereal
      (hprop_c c.1 c.2) (hlsc c.1 c.2) (hwc_bar c.1 c.2) hμ h1ρμ x
    dsimp only [r, τ, xTilde, shift] at hsh ⊢
    linarith [h_le_sup c]
  have h_conv_le := convex_moreauEnvelope_familySup_le hC_ne hC_conv hr_gamma hr_conc
    hh_gamma hh_eq hτ xTilde hbdd_r
  have h_le : TauCeti.moreauEnvelope (familySup C f) μ x ≤
      ⨆ c : C, TauCeti.moreauEnvelope (f c.1) μ x := by
    have hsh_f := NonsmoothOptimization.moreauEnvelope_eq_shifted_weak_ereal
      hprop hf_lsc hf_wc hμ h1ρμ x
    have h_shift_iSup : (⨆ c : C, TauCeti.moreauEnvelope (r c.1) τ xTilde) - shift =
        ⨆ c : C, TauCeti.moreauEnvelope (f c.1) μ x := by
      have hterm : ∀ c : C,
          TauCeti.moreauEnvelope (r c.1) τ xTilde - shift =
            TauCeti.moreauEnvelope (f c.1) μ x := fun c ↦ by
        have hsh := NonsmoothOptimization.moreauEnvelope_eq_shifted_weak_ereal
          (hprop_c c.1 c.2) (hlsc c.1 c.2) (hwc_bar c.1 c.2) hμ h1ρμ x
        dsimp only [r, τ, xTilde, shift] at hsh ⊢
        linarith
      refine le_antisymm ?_ ?_
      · rw [sub_le_iff_le_add]
        refine ciSup_le fun c ↦ ?_
        linarith [hterm c, le_ciSup hbdd_f c]
      · refine ciSup_le fun c ↦ ?_
        rw [← hterm c]
        exact sub_le_sub_right (le_ciSup hbdd_r c) shift
    dsimp only [h, τ, xTilde, shift] at hsh_f h_conv_le h_shift_iSup ⊢
    linarith
  exact ⟨le_antisymm h_le h_ge, hbdd_f⟩

/-- **Attainment of the supremum of Moreau envelopes** (Section 5):
if in addition `C` is compact and `c \mapsto f_c(x)` is upper semicontinuous on `C` for every
`x \in H`, then the active index set `C_\mu^f(x)` is nonempty. -/
theorem exists_mem_activeEnvSet [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {C : Set E} (hC_ne : C.Nonempty) (hC_conv : Convex ℝ C) (hC_comp : IsCompact C)
    {f : E → H → EReal} {ρ : E → ℝ}
    (hρ_nonneg : ∀ c ∈ C, 0 ≤ ρ c)
    (hprop_c : ∀ c ∈ C, TauCeti.IsProper (f c))
    (hlsc : ∀ c ∈ C, LowerSemicontinuous (f c))
    (hwc : ∀ c ∈ C, NonsmoothOptimization.IsErealWeaklyConvex (ρ c) (f c))
    (hprop : TauCeti.IsProper (familySup C f))
    (hbdd : BddAbove (ρ '' C))
    (hconc : ∀ x : H, ∀ c₁ ∈ C, ∀ c₂ ∈ C, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      (a : EReal) * f c₁ x + (b : EReal) * f c₂ x ≤ f (a • c₁ + b • c₂) x)
    (husc : ∀ x : H, UpperSemicontinuousOn (fun c ↦ f c x) C)
    {μ : ℝ≥0} (hμ : 0 < μ) (hρμ : sSup (ρ '' C) * (μ : ℝ) < 1) (x : H) :
    (activeEnvSet C f μ x).Nonempty := by
  set ρBar := sSup (ρ '' C)
  obtain ⟨_, _, _, _, hr_gamma⟩ :=
    isErealWeaklyConvex_familySup hC_ne hρ_nonneg hprop_c hlsc hwc hprop hbdd
  have hwc_bar : ∀ c ∈ C, NonsmoothOptimization.IsErealWeaklyConvex ρBar (f c) :=
    fun c hc ↦ (hwc c hc).mono (le_csSup hbdd ⟨c, hc, rfl⟩)
  have h1ρμ : 0 < 1 - ρBar * (μ : ℝ) := sub_pos.2 hρμ
  set τ : ℝ≥0 := Real.toNNReal ((μ : ℝ) / (1 - ρBar * (μ : ℝ)))
  have hτ : 0 < τ := Real.toNNReal_pos.2 (div_pos (NNReal.coe_pos.2 hμ) h1ρμ)
  set xTilde : H := (1 - ρBar * (μ : ℝ))⁻¹ • x
  set shift : ℝ := ρBar / (2 * (1 - ρBar * (μ : ℝ))) * ‖x‖ ^ 2
  let r : E → H → EReal := fun c y ↦ f c y + (((ρBar / 2) * ‖y‖ ^ 2 : ℝ) : EReal)
  have husc_r_env : UpperSemicontinuousOn
      (fun c : E ↦ TauCeti.moreauEnvelope (r c) τ xTilde) C := by
    have husc_inf : UpperSemicontinuousOn
        (fun c : E ↦ ⨅ y : H, (r c y + ((‖y - xTilde‖ ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal))) C := by
      refine upperSemicontinuousOn_iInf fun y ↦ ?_
      let iso := erealAddCoeOrderIso ((ρBar / 2) * ‖y‖ ^ 2 + ‖y - xTilde‖ ^ 2 / (2 * (τ : ℝ)))
      have heq : (fun c : E ↦ r c y + ((‖y - xTilde‖ ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal)) =
          fun c : E ↦ iso (f c y) := by
        ext c
        dsimp only [r, iso]
        rw [add_assoc, ← EReal.coe_add]
        rfl
      rw [heq]
      exact iso.continuous.comp_upperSemicontinuousOn (husc y) iso.monotone
    rw [upperSemicontinuousOn_iff_preimage_Ici] at husc_inf ⊢
    intro b
    obtain ⟨v, hv_closed, hv_eq⟩ := husc_inf (b : EReal)
    refine ⟨v, hv_closed, ?_⟩
    have hsub : C ∩ (fun c ↦ TauCeti.moreauEnvelope (r c) τ xTilde) ⁻¹' Ici b =
        C ∩ (fun c ↦ ⨅ y : H, (r c y + ((‖y - xTilde‖ ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal))) ⁻¹'
          Ici (b : EReal) := by
      ext c
      simp only [mem_inter_iff, mem_preimage, mem_Ici]
      refine and_congr_right fun hc ↦ ?_
      obtain ⟨hp_c, hc_c, hl_c⟩ := inGamma0_data (ψ := r c) (hr_gamma c hc)
      rw [← EReal.coe_le_coe_iff,
        TauCeti.coe_moreauEnvelope_eq_moreauYosida hp_c hc_c hl_c hτ xTilde,
        TauCeti.moreauYosida_eq_iInf]
      refine ⟨fun h ↦ h.trans (le_iInf fun y ↦ ?_), fun h ↦ h.trans (le_iInf fun y ↦ ?_)⟩
      · calc ⨅ z, r c z + ((edist xTilde z ^ 2 / (2 * (τ : ℝ≥0∞)) : ℝ≥0∞) : EReal)
            ≤ r c y + ((edist xTilde y ^ 2 / (2 * (τ : ℝ≥0∞)) : ℝ≥0∞) : EReal) := iInf_le _ y
          _ = r c y + ((‖y - xTilde‖ ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal) := by
            rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ, dist_eq_norm, norm_sub_rev xTilde y]
      · calc ⨅ z, r c z + ((‖z - xTilde‖ ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal)
            ≤ r c y + ((‖y - xTilde‖ ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal) := iInf_le _ y
          _ = r c y + ((edist xTilde y ^ 2 / (2 * (τ : ℝ≥0∞)) : ℝ≥0∞) : EReal) := by
            rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ, dist_eq_norm, norm_sub_rev xTilde y]
    exact hsub.trans hv_eq
  have husc_f_env : UpperSemicontinuousOn (fun c : E ↦ TauCeti.moreauEnvelope (f c) μ x) C := by
    rw [upperSemicontinuousOn_iff_preimage_Ici] at husc_r_env ⊢
    intro b
    obtain ⟨v, hv_closed, hv_eq⟩ := husc_r_env (b + shift)
    refine ⟨v, hv_closed, ?_⟩
    have hsub : C ∩ (fun c ↦ TauCeti.moreauEnvelope (f c) μ x) ⁻¹' Ici b =
        C ∩ (fun c ↦ TauCeti.moreauEnvelope (r c) τ xTilde) ⁻¹' Ici (b + shift) := by
      ext c
      simp only [mem_inter_iff, mem_preimage, mem_Ici]
      refine and_congr_right fun hc ↦ ?_
      have hsh := NonsmoothOptimization.moreauEnvelope_eq_shifted_weak_ereal
        (hprop_c c hc) (hlsc c hc) (hwc_bar c hc) hμ h1ρμ x
      dsimp only [r, τ, xTilde, shift] at hsh ⊢
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    exact hsub.trans hv_eq
  obtain ⟨cStar, hcStar, hmax⟩ := husc_f_env.exists_isMaxOn hC_ne hC_comp
  obtain ⟨hsup_eq, hbdd_f⟩ := moreauEnvelope_familySup_eq_iSup hC_ne hC_conv hρ_nonneg hprop_c
    hlsc hwc hprop hbdd hconc hμ hρμ x
  have : Nonempty C := hC_ne.to_subtype
  refine ⟨cStar, hcStar, ?_⟩
  rw [hsup_eq]
  exact le_antisymm (ciSup_le fun c ↦ hmax c.2) (le_ciSup hbdd_f ⟨cStar, hcStar⟩)

/-- **Proximity operator of a supremum of weakly convex functions**
(Section 5): for any active index `c \in C_\mu^f(x)`, the proximal
point of `f = \sup_{d \in C} f_d` at `x` coincides with the proximal point of `f_c` at `x`. -/
theorem proximalMap_familySup_eq
    {C : Set E} {f : E → H → EReal} {ρ : E → ℝ}
    (hprop_c : ∀ c ∈ C, TauCeti.IsProper (f c))
    (hlsc : ∀ c ∈ C, LowerSemicontinuous (f c))
    (hwc : ∀ c ∈ C, NonsmoothOptimization.IsErealWeaklyConvex (ρ c) (f c))
    (hprop : TauCeti.IsProper (familySup C f))
    (hbdd : BddAbove (ρ '' C))
    {μ : ℝ≥0} (hμ : 0 < μ) (hρμ : sSup (ρ '' C) * (μ : ℝ) < 1) {x : H}
    {c : E} (hc_act : c ∈ activeEnvSet C f μ x) :
    TauCeti.proximalMap (familySup C f) μ x = TauCeti.proximalMap (f c) μ x := by
  obtain ⟨hc, henv⟩ := hc_act
  set ρBar := sSup (ρ '' C)
  have h1ρμ : 0 < 1 - ρBar * (μ : ℝ) := sub_pos.2 hρμ
  have hf_lsc : LowerSemicontinuous (familySup C f) :=
    lowerSemicontinuous_iSup fun d : C ↦ hlsc d.1 d.2
  have hwc_bar : ∀ d ∈ C, NonsmoothOptimization.IsErealWeaklyConvex ρBar (f d) :=
    fun d hd ↦ (hwc d hd).mono (le_csSup hbdd ⟨d, hd, rfl⟩)
  have hf_wc : NonsmoothOptimization.IsErealWeaklyConvex ρBar (familySup C f) := by
    rw [NonsmoothOptimization.isErealWeaklyConvex_iff]
    intro u v a b ha hb hab
    rw [familySup_apply]
    refine iSup_le fun d ↦ ?_
    have hd := (hwc_bar d.1 d.2) u (mem_univ u) v (mem_univ v) a b ha hb hab
    refine hd.trans (add_le_add (add_le_add ?_ ?_) le_rfl)
    · exact ereal_coe_mul_le_coe_mul ha (le_familySup f d.2 u)
    · exact ereal_coe_mul_le_coe_mul hb (le_familySup f d.2 v)
  set p : H := TauCeti.proximalMap (familySup C f) μ x
  have hp_res := NonsmoothOptimization.proximalMap_mem_moreauYosidaResolvent_of_isErealWeaklyConvex
    hprop hf_lsc hf_wc hμ h1ρμ x
  have hp_eq := (TauCeti.mem_moreauYosidaResolvent_iff_eq_moreauYosida.1 hp_res).2
  have hmy_eq : TauCeti.moreauYosida (familySup C f) μ x = TauCeti.moreauYosida (f c) μ x := by
    rw [← NonsmoothOptimization.coe_moreauEnvelope_eq_moreauYosida_of_isErealWeaklyConvex
        hprop hf_lsc hf_wc hμ h1ρμ x,
      ← NonsmoothOptimization.coe_moreauEnvelope_eq_moreauYosida_of_isErealWeaklyConvex
        (hprop_c c hc) (hlsc c hc) (hwc_bar c hc) hμ h1ρμ x, henv]
  have hp_res_c : p ∈ TauCeti.moreauYosidaResolvent (f c) μ x := by
    rw [TauCeti.mem_moreauYosidaResolvent_iff_eq_moreauYosida]
    refine ⟨edist_ne_top x p, le_antisymm ?_
      (TauCeti.moreauYosida_le (f c) μ (edist_ne_top x p))⟩
    calc f c p + (edist x p ^ 2 / (2 * (μ : ℝ≥0∞)) : ℝ≥0∞)
        ≤ familySup C f p + (edist x p ^ 2 / (2 * (μ : ℝ≥0∞)) : ℝ≥0∞) :=
          add_le_add_left (le_familySup f hc p) _
      _ = TauCeti.moreauYosida (familySup C f) μ x := hp_eq
      _ = TauCeti.moreauYosida (f c) μ x := hmy_eq
  exact (NonsmoothOptimization.eq_proximalMap_iff_mem_moreauYosidaResolvent_of_isErealWeaklyConvex
    (hprop_c c hc) (hlsc c hc) (hwc_bar c hc) hμ h1ρμ).2 hp_res_c

/-- **Gradient of the Moreau envelope of a supremum of weakly convex functions**
(Section 5): for any active index `c \in C_\mu^f(x)`,
`\nabla f_\mu(x) = \mu^{-1}(x - \mathrm{prox}_{\mu f_c}(x))`. -/
theorem gradient_moreauEnvelope_familySup_eq
    {C : Set E} {f : E → H → EReal} {ρ : E → ℝ}
    (hprop_c : ∀ c ∈ C, TauCeti.IsProper (f c))
    (hlsc : ∀ c ∈ C, LowerSemicontinuous (f c))
    (hwc : ∀ c ∈ C, NonsmoothOptimization.IsErealWeaklyConvex (ρ c) (f c))
    (hprop : TauCeti.IsProper (familySup C f))
    (hbdd : BddAbove (ρ '' C))
    {μ : ℝ≥0} (hμ : 0 < μ) (hρμ : sSup (ρ '' C) * (μ : ℝ) < 1) {x : H}
    {c : E} (hc_act : c ∈ activeEnvSet C f μ x) :
    ∇ (TauCeti.moreauEnvelope (familySup C f) μ) x =
      ((μ : ℝ)⁻¹) • (x - TauCeti.proximalMap (f c) μ x) := by
  set ρBar := sSup (ρ '' C)
  have h1ρμ : 0 < 1 - ρBar * (μ : ℝ) := sub_pos.2 hρμ
  have hf_lsc : LowerSemicontinuous (familySup C f) :=
    lowerSemicontinuous_iSup fun d : C ↦ hlsc d.1 d.2
  have hwc_bar : ∀ d ∈ C, NonsmoothOptimization.IsErealWeaklyConvex ρBar (f d) :=
    fun d hd ↦ (hwc d hd).mono (le_csSup hbdd ⟨d, hd, rfl⟩)
  have hf_wc : NonsmoothOptimization.IsErealWeaklyConvex ρBar (familySup C f) := by
    rw [NonsmoothOptimization.isErealWeaklyConvex_iff]
    intro u v a b ha hb hab
    rw [familySup_apply]
    refine iSup_le fun d ↦ ?_
    have hd := (hwc_bar d.1 d.2) u (mem_univ u) v (mem_univ v) a b ha hb hab
    refine hd.trans (add_le_add (add_le_add ?_ ?_) le_rfl)
    · exact ereal_coe_mul_le_coe_mul ha (le_familySup f d.2 u)
    · exact ereal_coe_mul_le_coe_mul hb (le_familySup f d.2 v)
  rw [NonsmoothOptimization.gradient_moreauEnvelope_of_isErealWeaklyConvex
      hprop hf_lsc hf_wc hμ h1ρμ x,
    proximalMap_familySup_eq hprop_c hlsc hwc hprop hbdd hμ hρμ hc_act]

/-- **Combined active index attainment, proximal coincidence, and envelope gradient**
(Section 5): under compact convex upper semicontinuous hypotheses,
for every `\mu \in (0, 1/\bar{\rho})` and `x \in H`, `C_\mu^f(x)` is nonempty and every
`c \in C_\mu^f(x)` satisfies `\mathrm{prox}_{\mu f}(x) = \mathrm{prox}_{\mu f_c}(x)` and
`\nabla f_\mu(x) = \mu^{-1}(x - \mathrm{prox}_{\mu f_c}(x))`. -/
theorem exists_mem_activeEnvSet_proximalMap_eq [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {C : Set E} (hC_ne : C.Nonempty) (hC_conv : Convex ℝ C) (hC_comp : IsCompact C)
    {f : E → H → EReal} {ρ : E → ℝ}
    (hρ_nonneg : ∀ c ∈ C, 0 ≤ ρ c)
    (hprop_c : ∀ c ∈ C, TauCeti.IsProper (f c))
    (hlsc : ∀ c ∈ C, LowerSemicontinuous (f c))
    (hwc : ∀ c ∈ C, NonsmoothOptimization.IsErealWeaklyConvex (ρ c) (f c))
    (hprop : TauCeti.IsProper (familySup C f))
    (hbdd : BddAbove (ρ '' C))
    (hconc : ∀ x : H, ∀ c₁ ∈ C, ∀ c₂ ∈ C, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      (a : EReal) * f c₁ x + (b : EReal) * f c₂ x ≤ f (a • c₁ + b • c₂) x)
    (husc : ∀ x : H, UpperSemicontinuousOn (fun c ↦ f c x) C)
    {μ : ℝ≥0} (hμ : 0 < μ) (hρμ : sSup (ρ '' C) * (μ : ℝ) < 1) (x : H) :
    (activeEnvSet C f μ x).Nonempty ∧
      ∀ c ∈ activeEnvSet C f μ x,
        TauCeti.proximalMap (familySup C f) μ x = TauCeti.proximalMap (f c) μ x ∧
          ∇ (TauCeti.moreauEnvelope (familySup C f) μ) x =
            ((μ : ℝ)⁻¹) • (x - TauCeti.proximalMap (f c) μ x) :=
  ⟨exists_mem_activeEnvSet hC_ne hC_conv hC_comp hρ_nonneg hprop_c hlsc hwc hprop hbdd
      hconc husc hμ hρμ x,
    fun _ hc_act ↦
      ⟨proximalMap_familySup_eq hprop_c hlsc hwc hprop hbdd hμ hρμ hc_act,
        gradient_moreauEnvelope_familySup_eq hprop_c hlsc hwc hprop hbdd hμ hρμ hc_act⟩⟩

end SupremumMoreauAndProx

end

end

end Papers.arxiv_2502_00525
