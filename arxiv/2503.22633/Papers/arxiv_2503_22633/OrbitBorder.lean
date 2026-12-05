module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim van den Berg, Matthias Christandl,
   Vladimir Lysikov, Harold Nieuwboer, Michael Walter, Jeroen Zuiddam, "The moment polytope of
   matrix multiplication is not maximal", arXiv:2503.22633, https://arxiv.org/abs/2503.22633.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Papers.arxiv_2503_22633.Defs
public import Papers.arxiv_2503_22633.NullConeSep

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.MetricSpace.Basic
import Papers.arxiv_2503_22633.UniformMarginals

/-!
# Hilbert-Mumford Null Cone Criterion and Closed-Orbit Border Instability

This module proves Theorem 2.1 (`proposition_tensor_null_cone`: a tensor `T` is `SL`-unstable
iff every positive-degree homogeneous `SL`-invariant polynomial vanishes on `T`) and Lemma 3.4
(`lemma_orbit_border`: if `SL · S` is closed then every tensor in `closure (GL · S) \ (GL · S)`
is `SL`-unstable).
-/

public section

namespace Papers.arxiv_2503_22633

open Filter Metric Topology
open scoped Matrix

/-! ### Compact `SU`-Group Haar Averaging -/

section SUHaar

private noncomputable instance instTopSU (n : ℕ) :
    TopologicalSpace (Matrix.specialUnitaryGroup (Fin n) ℂ) :=
  instTopologicalSpaceSubtype

private theorem continuous_su_val (n : ℕ) :
    Continuous (fun u : Matrix.specialUnitaryGroup (Fin n) ℂ =>
      (u : Matrix (Fin n) (Fin n) ℂ)) :=
  continuous_induced_dom

private instance instIsTopologicalGroupSU (n : ℕ) :
    IsTopologicalGroup (Matrix.specialUnitaryGroup (Fin n) ℂ) where
  continuous_mul := Continuous.subtype_mk
    (continuous_fst.subtype_val.mul continuous_snd.subtype_val) _
  continuous_inv := Continuous.subtype_mk continuous_subtype_val.star _

private instance instCompactSpaceSU (n : ℕ) :
    CompactSpace (Matrix.specialUnitaryGroup (Fin n) ℂ) := by
  have hclosed : IsClosed
      (Matrix.specialUnitaryGroup (Fin n) ℂ : Set (Matrix (Fin n) (Fin n) ℂ)) := by
    have heq : (Matrix.specialUnitaryGroup (Fin n) ℂ : Set (Matrix (Fin n) (Fin n) ℂ)) =
        {A | A * star A = 1} ∩ {A | A.det = 1} := by
      ext A
      simp only [SetLike.mem_coe, Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff,
        Set.mem_inter_iff, Set.mem_ofPred_eq]
    rw [heq]
    exact (isClosed_eq (continuous_id.mul continuous_star) continuous_const).inter
      (isClosed_eq (Continuous.matrix_det continuous_id) continuous_const)
  have hsub : (Matrix.specialUnitaryGroup (Fin n) ℂ : Set (Matrix (Fin n) (Fin n) ℂ)) ⊆
      Set.pi Set.univ fun _ : Fin n => Set.pi Set.univ fun _ : Fin n =>
        Metric.closedBall (0 : ℂ) 1 := by
    intro A hA i _ j _
    rw [Metric.mem_closedBall, dist_zero_right]
    have hU : star A * A = 1 := Matrix.mem_unitaryGroup_iff'.mp hA.1
    have hjj := congr_fun (congr_fun hU j) j
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply, ↓reduceIte] at hjj
    have hsq_sum : (∑ k : Fin n, ‖A k j‖ ^ 2) = 1 := by
      apply Complex.ofReal_injective
      rw [Complex.ofReal_sum, Complex.ofReal_one, ← hjj]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    have hle : ‖A i j‖ ^ 2 ≤ 1 := by
      calc
        ‖A i j‖ ^ 2 ≤ ∑ k : Fin n, ‖A k j‖ ^ 2 :=
          Finset.single_le_sum (f := fun k => ‖A k j‖ ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
        _ = 1 := hsq_sum
    nlinarith [norm_nonneg (A i j)]
  have hbox : IsCompact (Set.pi Set.univ fun _ : Fin n => Set.pi Set.univ fun _ : Fin n =>
      Metric.closedBall (0 : ℂ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall (0 : ℂ) 1
  exact isCompact_univ_iff.mp (isCompact_iff_isCompact_univ.mp
    (IsCompact.of_isClosed_subset hbox hclosed hsub))

private abbrev SU3 (a b c : ℕ) :=
  Matrix.specialUnitaryGroup (Fin a) ℂ ×
  Matrix.specialUnitaryGroup (Fin b) ℂ ×
  Matrix.specialUnitaryGroup (Fin c) ℂ

private def su3ToSL3 {a b c : ℕ} (u : SU3 a b c) : SL3 a b c :=
  (⟨u.1.1, u.1.prop.2⟩, ⟨u.2.1.1, u.2.1.prop.2⟩, ⟨u.2.2.1, u.2.2.prop.2⟩)

private theorem su3ToSL3_mul {a b c : ℕ} (u v : SU3 a b c) :
    su3ToSL3 (u * v) = su3ToSL3 u * su3ToSL3 v := by
  ext <;> rfl

private theorem su3ToSL3_inv {a b c : ℕ} (u : SU3 a b c) :
    su3ToSL3 u⁻¹ = (su3ToSL3 u)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← su3ToSL3_mul, inv_mul_cancel]
  ext <;> rfl

private noncomputable def actPoly3 {a b c : ℕ} (g : SL3 a b c)
    (P : MvPolynomial (Fin a × Fin b × Fin c) ℂ) : MvPolynomial (Fin a × Fin b × Fin c) ℂ :=
  MvPolynomial.eval₂ MvPolynomial.C
    (fun p : Fin a × Fin b × Fin c =>
      ∑ i' : Fin a, ∑ j' : Fin b, ∑ k' : Fin c,
        MvPolynomial.C (g.1.1 p.1 i' * g.2.1.1 p.2.1 j' * g.2.2.1 p.2.2 k') *
          MvPolynomial.X (i', j', k')) P

private theorem evalPoly3_actPoly3 {a b c : ℕ} (g : SL3 a b c)
    (P : MvPolynomial (Fin a × Fin b × Fin c) ℂ) (T : Tensor3 a b c) :
    evalPoly3 (actPoly3 g P) T = evalPoly3 P (slAction3 g T) := by
  rw [evalPoly3_eq, evalPoly3_eq]; unfold actPoly3
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => rw [MvPolynomial.eval₂_add, map_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [MvPolynomial.eval₂_mul, MvPolynomial.eval_mul, MvPolynomial.eval_mul,
      MvPolynomial.eval₂_X, MvPolynomial.eval_X, hp]
    congr 1
    simp [slAction3_apply, map3_apply]

private theorem isHomogeneous_actPoly3 {a b c d : ℕ} (g : SL3 a b c)
    {P : MvPolynomial (Fin a × Fin b × Fin c) ℂ} (hP : P.IsHomogeneous d) :
    (actPoly3 g P).IsHomogeneous d := by
  unfold actPoly3
  simpa using hP.eval₂ (MvPolynomial.C : ℂ →+* MvPolynomial (Fin a × Fin b × Fin c) ℂ)
    (fun p => ∑ i' : Fin a, ∑ j' : Fin b, ∑ k' : Fin c,
      MvPolynomial.C (g.1.1 p.1 i' * g.2.1.1 p.2.1 j' * g.2.2.1 p.2.2 k') *
        MvPolynomial.X (i', j', k'))
    (fun r => MvPolynomial.isHomogeneous_C _ r)
    (fun p => MvPolynomial.IsHomogeneous.sum _ _ _ fun i' _ =>
      MvPolynomial.IsHomogeneous.sum _ _ _ fun j' _ =>
      MvPolynomial.IsHomogeneous.sum _ _ _ fun k' _ =>
      MvPolynomial.isHomogeneous_C_mul_X _ _)

private theorem exists_su3_invariant_poly {a b c : ℕ}
    (P : MvPolynomial (Fin a × Fin b × Fin c) ℂ)
    (T : Tensor3 a b c) (h0 : evalPoly3 P 0 = 0)
    (hT : ∀ S ∈ slOrbit3 T, evalPoly3 P S = 1) :
    ∃ Q : MvPolynomial (Fin a × Fin b × Fin c) ℂ,
      evalPoly3 Q 0 = 0 ∧ evalPoly3 Q T = 1 ∧
      ∀ (u : SU3 a b c) (S : Tensor3 a b c),
        evalPoly3 Q (slAction3 (su3ToSL3 u) S) = evalPoly3 Q S := by
  let _ms : MeasurableSpace (SU3 a b c) := borel (SU3 a b c)
  have _bs : BorelSpace (SU3 a b c) := ⟨rfl⟩
  let K₀ : TopologicalSpace.PositiveCompacts (SU3 a b c) :=
    ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
  let μ : MeasureTheory.Measure (SU3 a b c) := MeasureTheory.Measure.haarMeasure K₀
  have hμ_univ : μ Set.univ = 1 := MeasureTheory.Measure.haarMeasure_self
  let _pm : MeasureTheory.IsProbabilityMeasure μ := ⟨hμ_univ⟩
  let D := P.totalDegree
  let SMon : Finset ((Fin a × Fin b × Fin c) →₀ ℕ) :=
    (Finset.univ : Finset ((Fin a × Fin b × Fin c) → Fin (D + 1))).image
      (fun f => Finsupp.equivFunOnFinite.symm (fun p => (f p : ℕ)))
  have hSMon : ∀ (g : SL3 a b c), ∀ m ∈ (actPoly3 g P).support, m ∈ SMon := by
    intro g m hm
    have hm_deg : m.degree ≤ D := by
      have hdecomp : actPoly3 g P =
          ∑ d ∈ Finset.range (D + 1), actPoly3 g (P.homogeneousComponent d) := by
        have hPsum := P.sum_homogeneousComponent
        have hlin : actPoly3 g (∑ d ∈ Finset.range (D + 1), P.homogeneousComponent d) =
            ∑ d ∈ Finset.range (D + 1), actPoly3 g (P.homogeneousComponent d) := by
          unfold actPoly3
          rw [← MvPolynomial.coe_eval₂Hom, map_sum]
        rw [← hlin, hPsum]
      rw [hdecomp] at hm
      rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
        with ⟨d, hd_range, hd_supp⟩
      have hhom := isHomogeneous_actPoly3 g (P.homogeneousComponent_isHomogeneous d)
      have hdeg_eq : m.degree = d := by
        have hwt : m.weight 1 = m.degree := by
          rw [Finsupp.weight_apply, Finsupp.degree_apply]
          simp [Finsupp.sum]
        by_contra hne
        exact MvPolynomial.mem_support_iff.mp hd_supp (by
          by_contra hcz
          exact hne (hwt ▸ hhom hcz))
      exact hdeg_eq ▸ Nat.lt_succ_iff.mp (Finset.mem_range.mp hd_range)
    refine Finset.mem_image.mpr ⟨fun p => ⟨m p, Nat.lt_succ_of_le (by
      have hle_deg : m p ≤ m.degree := by
        by_cases hp : p ∈ m.support
        · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hp
        · rw [Finsupp.notMem_support_iff.mp hp]; exact Nat.zero_le _
      exact hle_deg.trans hm_deg)⟩, Finset.mem_univ _, ?_⟩
    ext p; simp
  let cfun (m : (Fin a × Fin b × Fin c) →₀ ℕ) (u : SU3 a b c) : ℂ :=
    (actPoly3 (su3ToSL3 u⁻¹) P).coeff m
  have hcont_sum : ∀ {α : Type} (s : Finset α) (F : α → SU3 a b c → ℂ),
      (∀ x ∈ s, Continuous (F x)) → Continuous (fun u => ∑ x ∈ s, F x u) := by
    intro α s F hF
    induction s using Finset.cons_induction with
    | empty => exact continuous_const
    | cons x s' hxs ih =>
      simp only [Finset.sum_cons]
      exact (hF x (Finset.mem_cons_self _ _)).add
        (ih fun y hy => hF y (Finset.mem_cons_of_mem hy))
  have hcont_cfun : ∀ m, Continuous (cfun m) := by
    intro m
    dsimp only [cfun]
    suffices h : ∀ Q : MvPolynomial (Fin a × Fin b × Fin c) ℂ,
        Continuous (fun u : SU3 a b c => (actPoly3 (su3ToSL3 u⁻¹) Q).coeff m) by
      exact h P
    intro Q
    induction Q using MvPolynomial.induction_on generalizing m with
    | C r =>
      simp only [actPoly3, MvPolynomial.eval₂_C]
      exact continuous_const
    | add Q₁ Q₂ hQ₁ hQ₂ =>
      have hadd_eq : (fun u : SU3 a b c => (actPoly3 (su3ToSL3 u⁻¹) (Q₁ + Q₂)).coeff m) =
          fun u => (actPoly3 (su3ToSL3 u⁻¹) Q₁).coeff m +
            (actPoly3 (su3ToSL3 u⁻¹) Q₂).coeff m := funext fun u => by
        dsimp only [actPoly3]
        rw [MvPolynomial.eval₂_add, AddMonoidAlgebra.coeff_add]
        rfl
      rw [hadd_eq]
      exact (hQ₁ m).add (hQ₂ m)
    | mul_X Q p hQ =>
      have hact_mul : ∀ u : SU3 a b c,
          (actPoly3 (su3ToSL3 u⁻¹) (Q * MvPolynomial.X p)).coeff m =
          (actPoly3 (su3ToSL3 u⁻¹) Q *
            ∑ i' : Fin a, ∑ j' : Fin b, ∑ k' : Fin c,
              MvPolynomial.C ((su3ToSL3 u⁻¹).1.1 p.1 i' * (su3ToSL3 u⁻¹).2.1.1 p.2.1 j' *
                (su3ToSL3 u⁻¹).2.2.1 p.2.2 k') * MvPolynomial.X (i', j', k')).coeff m :=
        fun u => by
          dsimp only [actPoly3]
          rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
      rw [funext hact_mul]
      simp_rw [Finset.mul_sum, MvPolynomial.coeff_sum]
      refine hcont_sum (Finset.univ : Finset (Fin a)) _ fun i' _ =>
        hcont_sum (Finset.univ : Finset (Fin b)) _ fun j' _ =>
        hcont_sum (Finset.univ : Finset (Fin c)) _ fun k' _ => ?_
      have hmul : ∀ u : SU3 a b c,
          (actPoly3 (su3ToSL3 u⁻¹) Q *
            (MvPolynomial.C ((su3ToSL3 u⁻¹).1.1 p.1 i' * (su3ToSL3 u⁻¹).2.1.1 p.2.1 j' *
              (su3ToSL3 u⁻¹).2.2.1 p.2.2 k') * MvPolynomial.X (i', j', k'))).coeff m =
          ((su3ToSL3 u⁻¹).1.1 p.1 i' * (su3ToSL3 u⁻¹).2.1.1 p.2.1 j' *
              (su3ToSL3 u⁻¹).2.2.1 p.2.2 k') *
            (if Finsupp.single (i', j', k') 1 ≤ m then
              (actPoly3 (su3ToSL3 u⁻¹) Q).coeff (m - Finsupp.single (i', j', k') 1)
            else 0) := by
        intro u
        rw [← mul_assoc, mul_comm _ (MvPolynomial.C _), mul_assoc, MvPolynomial.coeff_C_mul]
        congr 1
        by_cases hm_le : Finsupp.single (i', j', k') 1 ≤ m
        · rw [ite_eq_left hm_le, MvPolynomial.coeff_mul]
          rw [Finset.sum_eq_single (m - Finsupp.single (i', j', k') 1,
              Finsupp.single (i', j', k') 1)]
          · rw [MvPolynomial.coeff_X, ite_eq_left rfl, mul_one]
          · intro x hx hne
            rcases Finset.mem_antidiagonal.mp hx with hadd
            by_cases hx2 : x.2 = Finsupp.single (i', j', k') 1
            · exfalso; apply hne; ext p'
              · have h1 := congrArg (fun f => f p') hadd
                have h2 := congrArg (fun f => f p') hx2
                dsimp at h1 h2 ⊢
                omega
              · rw [hx2]
            · rw [MvPolynomial.coeff_X, ite_eq_right (Ne.symm hx2), mul_zero]
          · intro hnot
            exfalso; apply hnot
            rw [Finset.mem_antidiagonal]
            exact tsub_add_cancel_of_le hm_le
        · rw [ite_eq_right hm_le, MvPolynomial.coeff_mul, Finset.sum_eq_zero]
          intro x hx
          rcases Finset.mem_antidiagonal.mp hx with hadd
          by_cases hx2 : x.2 = Finsupp.single (i', j', k') 1
          · exfalso; apply hm_le; rw [← hadd, hx2]; exact le_add_self
          · rw [MvPolynomial.coeff_X, ite_eq_right (Ne.symm hx2), mul_zero]
      simp_rw [hmul]
      have hcont_entry : Continuous (fun u : SU3 a b c =>
          (su3ToSL3 u⁻¹).1.1 p.1 i' * (su3ToSL3 u⁻¹).2.1.1 p.2.1 j' *
            (su3ToSL3 u⁻¹).2.2.1 p.2.2 k') := by
        have hinv : Continuous (fun u : SU3 a b c => u⁻¹) := continuous_inv
        have h1 : Continuous (fun u : SU3 a b c => (u⁻¹).1.1 p.1 i') :=
          (continuous_apply i').comp ((continuous_apply p.1).comp
            ((continuous_su_val a).comp (continuous_fst.comp hinv)))
        have h2 : Continuous (fun u : SU3 a b c => (u⁻¹).2.1.1 p.2.1 j') :=
          (continuous_apply j').comp ((continuous_apply p.2.1).comp
            ((continuous_su_val b).comp ((continuous_fst.comp continuous_snd).comp hinv)))
        have h3 : Continuous (fun u : SU3 a b c => (u⁻¹).2.2.1 p.2.2 k') :=
          (continuous_apply k').comp ((continuous_apply p.2.2).comp
            ((continuous_su_val c).comp ((continuous_snd.comp continuous_snd).comp hinv)))
        exact (h1.mul h2).mul h3
      by_cases hm_le : Finsupp.single (i', j', k') 1 ≤ m
      · simp only [hm_le, ↓reduceIte]
        exact hcont_entry.mul (hQ (m - Finsupp.single (i', j', k') 1))
      · simp only [hm_le, ↓reduceIte, mul_zero]; exact continuous_const
  let Q : MvPolynomial (Fin a × Fin b × Fin c) ℂ :=
    ∑ m ∈ SMon, MvPolynomial.monomial m (∫ u : SU3 a b c, cfun m u ∂μ)
  have heval_Q : ∀ S : Tensor3 a b c,
      evalPoly3 Q S = ∫ u : SU3 a b c, evalPoly3 P (slAction3 (su3ToSL3 u⁻¹) S) ∂μ := by
    intro S
    have hcoeff_int : ∀ m, MeasureTheory.Integrable (fun u : SU3 a b c =>
        cfun m u * (∏ p : Fin a × Fin b × Fin c, S p.1 p.2.1 p.2.2 ^ m p)) μ := fun m =>
      ((hcont_cfun m).mul_const _).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have heval_sum : ∀ u : SU3 a b c,
        evalPoly3 P (slAction3 (su3ToSL3 u⁻¹) S) =
          ∑ m ∈ SMon, cfun m u * (∏ p : Fin a × Fin b × Fin c, S p.1 p.2.1 p.2.2 ^ m p) := by
      intro u
      rw [← evalPoly3_actPoly3, evalPoly3_eq]
      rw [MvPolynomial.eval_eq']
      refine Finset.sum_subset (hSMon (su3ToSL3 u⁻¹)) ?_
      intro m _ hm_not
      rw [MvPolynomial.notMem_support_iff.mp hm_not, zero_mul]
    simp_rw [heval_sum]
    have hint_sum : ∀ s : Finset ((Fin a × Fin b × Fin c) →₀ ℕ),
        (∫ u : SU3 a b c, ∑ m ∈ s, cfun m u *
            (∏ p : Fin a × Fin b × Fin c, S p.1 p.2.1 p.2.2 ^ m p) ∂μ) =
          ∑ m ∈ s, ∫ u : SU3 a b c, cfun m u *
            (∏ p : Fin a × Fin b × Fin c, S p.1 p.2.1 p.2.2 ^ m p) ∂μ := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons m s hms ih =>
        simp only [Finset.sum_cons]
        have hint1 := hcoeff_int m
        have hint2 : MeasureTheory.Integrable (fun u : SU3 a b c =>
            ∑ m' ∈ s, cfun m' u * (∏ p : Fin a × Fin b × Fin c, S p.1 p.2.1 p.2.2 ^ m' p)) μ := by
          clear ih hms
          induction s using Finset.cons_induction with
          | empty => simp
          | cons m' s' hm's' ih' =>
            simp only [Finset.sum_cons]
            exact (hcoeff_int m').add ih'
        rw [MeasureTheory.integral_add hint1 hint2, ih]
    rw [hint_sum SMon]
    unfold Q
    rw [evalPoly3_eq]
    simp only [map_sum, MvPolynomial.eval_monomial]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [MeasureTheory.integral_mul_const, Finsupp.prod_fintype m _ (fun _ => pow_zero _)]
  refine ⟨Q, ?_, ?_, ?_⟩
  · rw [heval_Q 0]
    have hz : ∀ u : SU3 a b c, evalPoly3 P (slAction3 (su3ToSL3 u⁻¹) 0) = 0 := fun u => by
      simp [slAction3_apply, map3_zero, h0]
    simp [hz]
  · rw [heval_Q T]
    have h1 : ∀ u : SU3 a b c, evalPoly3 P (slAction3 (su3ToSL3 u⁻¹) T) = 1 := fun u =>
      hT _ ⟨su3ToSL3 u⁻¹, rfl⟩
    simp [h1]
  · intro v S
    rw [heval_Q, heval_Q]
    have hshift : ∀ u : SU3 a b c,
        evalPoly3 P (slAction3 (su3ToSL3 u⁻¹) (slAction3 (su3ToSL3 v) S)) =
          evalPoly3 P (slAction3 (su3ToSL3 (v⁻¹ * u)⁻¹) S) := by
      intro u
      rw [← slAction3_mul]
      congr 2
      rw [su3ToSL3_inv, su3ToSL3_inv, su3ToSL3_mul, su3ToSL3_inv, mul_inv_rev, inv_inv]
    simp_rw [hshift]
    exact MeasureTheory.integral_mul_left_eq_self
      (fun u => evalPoly3 P (slAction3 (su3ToSL3 u⁻¹) S)) v⁻¹

private theorem homogeneousComponent_su3_invariant {a b c d : ℕ}
    {Q : MvPolynomial (Fin a × Fin b × Fin c) ℂ}
    (hQ : ∀ (u : SU3 a b c) (S : Tensor3 a b c),
      evalPoly3 Q (slAction3 (su3ToSL3 u) S) = evalPoly3 Q S)
    (u : SU3 a b c) (S : Tensor3 a b c) :
    evalPoly3 (Q.homogeneousComponent d) (slAction3 (su3ToSL3 u) S) =
      evalPoly3 (Q.homogeneousComponent d) S := by
  let N := Q.totalDegree
  let pL : Polynomial ℂ := ∑ i ∈ Finset.range (N + 1),
    Polynomial.monomial i (evalPoly3 (Q.homogeneousComponent i) (slAction3 (su3ToSL3 u) S))
  let pR : Polynomial ℂ := ∑ i ∈ Finset.range (N + 1),
    Polynomial.monomial i (evalPoly3 (Q.homogeneousComponent i) S)
  have hp_eq : ∀ z : ℂ, pL.eval z = pR.eval z := by
    intro z
    have hsum : ∀ R : Tensor3 a b c,
        (∑ i ∈ Finset.range (N + 1), z ^ i * evalPoly3 (Q.homogeneousComponent i) R) =
          evalPoly3 Q (z • R) := by
      intro R
      calc
        ∑ i ∈ Finset.range (N + 1), z ^ i * evalPoly3 (Q.homogeneousComponent i) R
            = ∑ i ∈ Finset.range (N + 1), evalPoly3 (Q.homogeneousComponent i) (z • R) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              exact (evalPoly3_smul_homogeneous (Q.homogeneousComponent_isHomogeneous i) z R).symm
        _ = evalPoly3 (∑ i ∈ Finset.range (N + 1), Q.homogeneousComponent i) (z • R) := by
              simp [evalPoly3_eq, map_sum]
        _ = evalPoly3 Q (z • R) := by rw [Q.sum_homogeneousComponent]
    simp only [pL, pR, ← Polynomial.coe_evalRingHom, map_sum]
    have hmono : ∀ i : ℕ, (Polynomial.evalRingHom z)
        (Polynomial.monomial i (evalPoly3 (Q.homogeneousComponent i)
          (slAction3 (su3ToSL3 u) S))) =
        z ^ i * evalPoly3 (Q.homogeneousComponent i) (slAction3 (su3ToSL3 u) S) := fun i => by
      simp [Polynomial.coe_evalRingHom, mul_comm]
    have hmonoR : ∀ i : ℕ, (Polynomial.evalRingHom z)
        (Polynomial.monomial i (evalPoly3 (Q.homogeneousComponent i) S)) =
        z ^ i * evalPoly3 (Q.homogeneousComponent i) S := fun i => by
      simp [Polynomial.coe_evalRingHom, mul_comm]
    simp_rw [hmono, hmonoR]
    have hsm : slAction3 (su3ToSL3 u) (z • S) = z • slAction3 (su3ToSL3 u) S := by
      rw [slAction3_apply]; exact map3_smul _ _ _ z S
    rw [hsum, hsum, ← hsm]
    exact hQ u (z • S)
  have hp_poly : pL = pR := Polynomial.funext hp_eq
  by_cases hd : d < N + 1
  · have hcoeff := congrArg (fun p : Polynomial ℂ => p.coeff d) hp_poly
    have hcoeff_sum : ∀ (s : Finset ℕ) (f : ℕ → Polynomial ℂ),
        (∑ i ∈ s, f i).coeff d = ∑ i ∈ s, (f i).coeff d := by
      intro s f
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s has ih => rw [Finset.sum_cons, Finset.sum_cons, Polynomial.coeff_add, ih]
    have hsum_eval : ∀ v : ℕ → ℂ,
        (∑ i ∈ Finset.range (N + 1), Polynomial.monomial i (v i)).coeff d = v d := by
      intro v
      rw [hcoeff_sum, Finset.sum_eq_single_of_mem d (Finset.mem_range.mpr hd)]
      · simp
      · intro i _ hi; simp [Polynomial.coeff_monomial, hi]
    dsimp only [pL, pR] at hcoeff
    rw [hsum_eval, hsum_eval] at hcoeff
    exact hcoeff
  · have hzero : Q.homogeneousComponent d = 0 :=
      MvPolynomial.homogeneousComponent_eq_zero d Q (by omega)
    simp [hzero, evalPoly3_eq]

/-! ### Upgrading `SU`-Invariance to `SL`-Invariance -/

private noncomputable def diagPairSL {n : ℕ} (k : Fin n) (hk : (k : ℕ) + 1 < n) (t : ℂ)
    (ht : t ≠ 0) : Matrix.SpecialLinearGroup (Fin n) ℂ :=
  ⟨Matrix.diagonal (fun i => if i = k then t else if (i : ℕ) = n - 1 then t⁻¹ else 1), by
    rw [Matrix.det_diagonal]
    have hn_pos : 0 < n := lt_of_le_of_lt (Nat.zero_le _) hk
    let last : Fin n := ⟨n - 1, Nat.sub_lt hn_pos Nat.one_pos⟩
    have hne : k ≠ last := fun h => by
      have := congrArg Fin.val h
      dsimp only [last] at this
      omega
    have hlast_eq : ∀ i : Fin n, ((i : ℕ) = n - 1) ↔ i = last := fun i => by
      constructor
      · intro hi; exact Fin.ext hi
      · intro hi; subst hi; rfl
    simp_rw [hlast_eq]
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n => i = k ∨ i = last)]
    have h1 : (∏ i ∈ Finset.univ.filter (fun i : Fin n => i = k ∨ i = last),
        if i = k then t else if i = last then t⁻¹ else 1) = t * t⁻¹ := by
      have hfil : Finset.univ.filter (fun i : Fin n => i = k ∨ i = last) = {k, last} := by
        ext i; simp
      simp only [hfil, Finset.prod_pair hne, ↓reduceIte, hne.symm]
    have h2 : (∏ i ∈ Finset.univ.filter (fun i : Fin n => ¬ (i = k ∨ i = last)),
        if i = k then t else if i = last then t⁻¹ else 1) = 1 := by
      refine Finset.prod_eq_one fun i hi => ?_
      have hi' := (Finset.mem_filter.mp hi).2
      push Not at hi'
      simp [hi'.1, hi'.2]
    rw [h1, h2, mul_one, mul_inv_cancel₀ ht]⟩

private theorem slInvariant_diagPair_of_homogeneous_su3 {a b c d : ℕ}
    {Q : MvPolynomial (Fin a × Fin b × Fin c) ℂ} (hQ_hom : Q.IsHomogeneous d)
    (hQ : ∀ (u : SU3 a b c) (S : Tensor3 a b c),
      evalPoly3 Q (slAction3 (su3ToSL3 u) S) = evalPoly3 Q S)
    (k : Fin a) (hk : (k : ℕ) + 1 < a) (r : ℝ) (hr : 0 < r) (R : Tensor3 a b c) :
    evalPoly3 Q (slAction3 (diagPairSL k hk (r : ℂ) (Complex.ofReal_ne_zero.mpr (ne_of_gt hr)),
      1, 1) R) = evalPoly3 Q R := by
  have ha_pos : 0 < a := lt_of_le_of_lt (Nat.zero_le _) hk
  let last : Fin a := ⟨a - 1, Nat.sub_lt ha_pos Nat.one_pos⟩
  have hne_kl : k ≠ last := fun h => by
    have := congrArg Fin.val h
    dsimp only [last] at this; omega
  let wPoly (i : Fin a) : Polynomial ℂ :=
    if i = k then (Polynomial.C 1 + Polynomial.C Complex.I * Polynomial.X) ^ 2
    else if i = last then (Polynomial.C 1 - Polynomial.C Complex.I * Polynomial.X) ^ 2
    else Polynomial.C 1 + Polynomial.X ^ 2
  let evalW (p : Fin a × Fin b × Fin c) : Polynomial ℂ :=
    wPoly p.1 * Polynomial.C (R p.1 p.2.1 p.2.2)
  let p_num : Polynomial ℂ := MvPolynomial.eval evalW (MvPolynomial.map Polynomial.C Q)
  let p_den : Polynomial ℂ := Polynomial.C 1 + Polynomial.X ^ 2
  let P_diff : Polynomial ℂ := p_num - p_den ^ d * Polynomial.C (evalPoly3 Q R)
  have hp_num_eval : ∀ z : ℂ, p_num.eval z =
      evalPoly3 Q (map3 (Matrix.diagonal fun i => (wPoly i).eval z) 1 1 R) := by
    intro z
    have heval_gen : ∀ P : MvPolynomial (Fin a × Fin b × Fin c) ℂ,
        (MvPolynomial.eval evalW (MvPolynomial.map Polynomial.C P)).eval z =
        MvPolynomial.eval (fun p => (wPoly p.1).eval z * R p.1 p.2.1 p.2.2) P := by
      intro P
      induction P using MvPolynomial.induction_on with
      | C r => simp
      | add p q hp hq =>
        simp only [map_add, Polynomial.eval_add, hp, hq]
      | mul_X p i hp =>
        simp only [map_mul, MvPolynomial.map_X, MvPolynomial.eval_X, Polynomial.eval_mul, hp]
        simp [evalW]
    have heval_map : (p_num.eval z) =
        MvPolynomial.eval (fun p => (wPoly p.1).eval z * R p.1 p.2.1 p.2.2) Q :=
      heval_gen Q
    have hdiag_t : (fun p : Fin a × Fin b × Fin c => (wPoly p.1).eval z * R p.1 p.2.1 p.2.2) =
        (fun p : Fin a × Fin b × Fin c =>
          (map3 (Matrix.diagonal fun i => (wPoly i).eval z) 1 1 R) p.1 p.2.1 p.2.2) := by
      ext ⟨i, j, l⟩
      simp [map3_apply, Matrix.diagonal_apply, Matrix.one_apply]
    rw [heval_map, hdiag_t]
    rfl
  have hP_diff_real : ∀ z : ℝ, P_diff.eval (z : ℂ) = 0 := by
    intro z
    have h1z2 : (1 + (z : ℂ) ^ 2) ≠ 0 := by
      norm_cast; positivity
    have hfac : (1 : ℂ) + (z : ℂ) ^ 2 = (1 - Complex.I * (z : ℂ)) * (1 + Complex.I * (z : ℂ)) := by
      calc
        1 + (z : ℂ) ^ 2 = 1 - (Complex.I * (z : ℂ)) ^ 2 := by rw [mul_pow, Complex.I_sq]; ring
        _ = (1 - Complex.I * (z : ℂ)) * (1 + Complex.I * (z : ℂ)) := by ring
    have h1m : 1 - Complex.I * (z : ℂ) ≠ 0 := fun h => h1z2 (by rw [hfac, h, zero_mul])
    have h1p : 1 + Complex.I * (z : ℂ) ≠ 0 := fun h => h1z2 (by rw [hfac, h, mul_zero])
    let c := (1 + Complex.I * (z : ℂ)) / (1 - Complex.I * (z : ℂ))
    have hc_unit : c * star c = 1 := by
      dsimp only [c]
      rw [Complex.star_def, map_div₀, map_add, map_sub, map_one, map_mul, Complex.conj_I,
        Complex.conj_ofReal]
      have hdiv : ((1 + (-Complex.I) * (z : ℂ)) / (1 - (-Complex.I) * (z : ℂ))) =
          (1 - Complex.I * (z : ℂ)) / (1 + Complex.I * (z : ℂ)) := by ring_nf
      rw [hdiv]
      field_simp [h1m, h1p]
    have hc_ne : c ≠ 0 := fun h0 => by rw [h0, zero_mul] at hc_unit; exact zero_ne_one hc_unit
    let u₁ : Matrix.specialUnitaryGroup (Fin a) ℂ :=
      ⟨(diagPairSL k hk c hc_ne).1, by
        refine ⟨Matrix.mem_unitaryGroup_iff.mpr ?_, (diagPairSL k hk c hc_ne).prop⟩
        dsimp only [diagPairSL]
        rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
          Matrix.diagonal_mul_diagonal]
        ext i j
        simp only [Matrix.diagonal_apply, Matrix.one_apply]
        by_cases hij : i = j
        · subst hij
          simp only [↓reduceIte, Pi.star_apply]
          split_ifs
          · exact hc_unit
          · rw [star_inv₀, ← mul_inv_rev, mul_comm (star c) c, hc_unit, inv_one]
          · simp
        · simp [hij]⟩
    have hw_eq : (Matrix.diagonal fun i => (wPoly i).eval (z : ℂ)) =
        (1 + (z : ℂ) ^ 2) • u₁.1 := by
      ext i j
      simp only [Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul, u₁, diagPairSL]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte]
        by_cases h1 : i = k
        · simp only [wPoly, h1, ↓reduceIte, Polynomial.eval_pow, Polynomial.eval_add,
            Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X, c]
          rw [hfac]; field_simp [h1m]
        · dsimp only [wPoly]
          rw [ite_eq_right (c := i = k) h1, ite_eq_right (c := i = k) h1]
          by_cases h2 : (i : ℕ) = a - 1
          · have hl_eq : i = last := Fin.ext h2
            rw [ite_eq_left (c := i = last) hl_eq, ite_eq_left (c := (i : ℕ) = a - 1) h2]
            simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_C,
              Polynomial.eval_mul, Polynomial.eval_X, c, inv_div]
            rw [hfac]; field_simp [h1p]
          · have hl_ne : i ≠ last := fun h => h2 (congrArg Fin.val h)
            rw [ite_eq_right (c := i = last) hl_ne, ite_eq_right (c := (i : ℕ) = a - 1) h2]
            simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_pow,
              Polynomial.eval_X, mul_one]
      · simp [hij]
    have hmap_smul : map3 (Matrix.diagonal fun i => (wPoly i).eval (z : ℂ)) 1 1 R =
        (1 + (z : ℂ) ^ 2) • slAction3 (su3ToSL3 (u₁, 1, 1)) R := by
      rw [hw_eq]
      ext i j l
      simp [map3_apply, slAction3_apply, su3ToSL3, Matrix.one_apply, Finset.mul_sum, mul_assoc]
    rw [show P_diff.eval (z : ℂ) =
      p_num.eval (z : ℂ) - (p_den.eval (z : ℂ)) ^ d * evalPoly3 Q R from
      by simp [P_diff]]
    rw [hp_num_eval, hmap_smul, evalPoly3_smul_homogeneous hQ_hom, hQ (u₁, 1, 1) R]
    simp [p_den]
  have hP_diff_zero : P_diff = 0 := by
    by_contra hne
    have hinj : Function.Injective (Complex.ofReal : ℝ → ℂ) := Complex.ofReal_injective
    have hinf : (Set.univ : Set ℝ).Infinite := Set.infinite_univ
    have hsub : Set.range (Complex.ofReal : ℝ → ℂ) ⊆ (P_diff.roots.toFinset : Set ℂ) := by
      rintro _ ⟨z, rfl⟩
      exact Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr
        ((Polynomial.mem_roots hne).mpr (hP_diff_real z)))
    exact (Finset.finite_toSet P_diff.roots.toFinset).not_infinite
      ((hinf.image (fun x _ y _ h => hinj h)).mono (by simpa using hsub))
  let z₀ : ℂ := -Complex.I * ((r : ℂ) - 1) / ((r : ℂ) + 1)
  have hr1_ne : (r : ℂ) + 1 ≠ 0 := by norm_cast; positivity
  have hr_ne : (r : ℂ) ≠ 0 := by norm_cast; positivity
  have h1pz₀ : 1 + z₀ ^ 2 ≠ 0 := by
    have hval : 1 + z₀ ^ 2 = 4 * (r : ℂ) / ((r : ℂ) + 1) ^ 2 := by
      dsimp only [z₀]
      rw [div_pow, mul_pow, neg_pow, Complex.I_sq]
      field_simp [hr1_ne]
      ring
    rw [hval]
    exact div_ne_zero (mul_ne_zero (by norm_num) hr_ne) (pow_ne_zero 2 hr1_ne)
  have hcayley : (1 + Complex.I * z₀) / (1 - Complex.I * z₀) = (r : ℂ) := by
    dsimp only [z₀]
    have hI : Complex.I * (-Complex.I * ((r : ℂ) - 1) / ((r : ℂ) + 1)) =
        ((r : ℂ) - 1) / ((r : ℂ) + 1) := by
      calc
        Complex.I * (-Complex.I * ((r : ℂ) - 1) / ((r : ℂ) + 1))
            = (-(Complex.I * Complex.I)) * ((r : ℂ) - 1) / ((r : ℂ) + 1) := by ring
        _ = ((r : ℂ) - 1) / ((r : ℂ) + 1) := by rw [Complex.I_mul_I, neg_neg, one_mul]
    rw [hI]
    field_simp [hr1_ne]
    ring
  have hfac₀ : 1 + z₀ ^ 2 = (1 - Complex.I * z₀) * (1 + Complex.I * z₀) := by
    calc 1 + z₀ ^ 2 = 1 - (Complex.I * z₀) ^ 2 := by rw [mul_pow, Complex.I_sq]; ring
    _ = (1 - Complex.I * z₀) * (1 + Complex.I * z₀) := by ring
  have h1m₀ : 1 - Complex.I * z₀ ≠ 0 := fun h => h1pz₀ (by rw [hfac₀, h, zero_mul])
  have h1p₀ : 1 + Complex.I * z₀ ≠ 0 := fun h => h1pz₀ (by rw [hfac₀, h, mul_zero])
  have hw₀ : (Matrix.diagonal fun i => (wPoly i).eval z₀) =
      (1 + z₀ ^ 2) • (diagPairSL k hk (r : ℂ) (Complex.ofReal_ne_zero.mpr (ne_of_gt hr))).1 := by
    ext i j
    simp only [Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul, diagPairSL]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      by_cases h1 : i = k
      · simp only [wPoly, h1, ↓reduceIte, Polynomial.eval_pow, Polynomial.eval_add,
          Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X]
        calc ((1 : ℂ) + Complex.I * z₀) ^ 2 =
            (1 + z₀ ^ 2) * ((1 + Complex.I * z₀) / (1 - Complex.I * z₀)) := by
              rw [hfac₀]; field_simp [h1m₀]
          _ = (1 + z₀ ^ 2) * (r : ℂ) := by rw [hcayley]
      · dsimp only [wPoly]
        rw [ite_eq_right (c := i = k) h1, ite_eq_right (c := i = k) h1]
        by_cases h2 : (i : ℕ) = a - 1
        · have hl_eq : i = last := Fin.ext h2
          rw [ite_eq_left (c := i = last) hl_eq, ite_eq_left (c := (i : ℕ) = a - 1) h2]
          simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_C,
            Polynomial.eval_mul, Polynomial.eval_X]
          have hinv_c : (r : ℂ)⁻¹ = (1 - Complex.I * z₀) / (1 + Complex.I * z₀) := by
            rw [← hcayley, inv_div]
          calc ((1 : ℂ) - Complex.I * z₀) ^ 2 =
              (1 + z₀ ^ 2) * ((1 - Complex.I * z₀) / (1 + Complex.I * z₀)) := by
                rw [hfac₀]; field_simp [h1p₀]
            _ = (1 + z₀ ^ 2) * (r : ℂ)⁻¹ := by rw [hinv_c]
        · have hl_ne : i ≠ last := fun h => h2 (congrArg Fin.val h)
          rw [ite_eq_right (c := i = last) hl_ne, ite_eq_right (c := (i : ℕ) = a - 1) h2]
          simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_pow,
            Polynomial.eval_X, mul_one]
    · simp [hij]
  have hP0 := congrArg (fun p : Polynomial ℂ => p.eval z₀) hP_diff_zero
  rw [Polynomial.eval_zero, show P_diff.eval z₀ =
    p_num.eval z₀ - (p_den.eval z₀) ^ d * evalPoly3 Q R
    from by simp [P_diff]] at hP0
  rw [hp_num_eval, hw₀] at hP0
  have hmap_smul₀ :
      map3 ((1 + z₀ ^ 2) • (diagPairSL k hk (r : ℂ) (Complex.ofReal_ne_zero.mpr (ne_of_gt hr))).1)
        1 1 R =
      (1 + z₀ ^ 2) • slAction3 (diagPairSL k hk (r : ℂ) (Complex.ofReal_ne_zero.mpr (ne_of_gt hr)),
        1, 1) R := by
    ext i j l
    simp [map3_apply, slAction3_apply, Matrix.one_apply, Finset.mul_sum, mul_assoc]
  rw [hmap_smul₀, evalPoly3_smul_homogeneous hQ_hom] at hP0
  have hpden₀ : p_den.eval z₀ = 1 + z₀ ^ 2 := by simp [p_den]
  rw [hpden₀, sub_eq_zero] at hP0
  exact mul_left_cancel₀ (pow_ne_zero d h1pz₀) hP0

private theorem slInvariant_diag_of_homogeneous_su3_mode1 {a b c d : ℕ}
    {Q : MvPolynomial (Fin a × Fin b × Fin c) ℂ} (hQ_hom : Q.IsHomogeneous d)
    (hQ : ∀ (u : SU3 a b c) (S : Tensor3 a b c),
      evalPoly3 Q (slAction3 (su3ToSL3 u) S) = evalPoly3 Q S)
    (f : Fin a → ℝ) (hf_pos : ∀ i, 0 < f i) (hf_prod : ∏ i, f i = 1) (S : Tensor3 a b c) :
    evalPoly3 Q (slAction3 (⟨Matrix.diagonal (fun i => (f i : ℂ)), by
      rw [Matrix.det_diagonal]; exact_mod_cast hf_prod⟩, 1, 1) S) =
      evalPoly3 Q S := by
  rcases Nat.eq_zero_or_pos a with rfl | ha_pos
  · let M0 : Matrix.SpecialLinearGroup (Fin 0) ℂ :=
      ⟨Matrix.diagonal (fun i => (f i : ℂ)), by rw [Matrix.det_diagonal]; simp⟩
    have heq : M0 = 1 := by ext i; exact absurd i.isLt (Nat.not_lt_zero _)
    have heq3 : (M0,
        (1 : Matrix.SpecialLinearGroup (Fin b) ℂ),
        (1 : Matrix.SpecialLinearGroup (Fin c) ℂ)) = 1 :=
      Prod.ext heq rfl
    change evalPoly3 Q (slAction3 (M0, 1, 1) S) = evalPoly3 Q S
    rw [heq3, slAction3_one]
  · have hind : ∀ rem : ℕ, ∀ m : ℕ, m + rem = a - 1 →
        ∀ (g : Fin a → ℝ) (hg_pos : ∀ i, 0 < g i) (hg_prod : ∏ i, g i = 1),
        (∀ i : Fin a, (i : ℕ) < m → g i = 1) →
        evalPoly3 Q (slAction3 (⟨Matrix.diagonal (fun i => (g i : ℂ)), by
          rw [Matrix.det_diagonal]; exact_mod_cast hg_prod⟩, 1, 1) S) =
          evalPoly3 Q S := by
      intro rem
      induction rem with
      | zero =>
        intro m hm g hg_pos hg_prod hg_eq
        have hm_eq : m = a - 1 := by omega
        have hg_all : ∀ i : Fin a, g i = 1 := by
          let last : Fin a := ⟨a - 1, Nat.sub_lt ha_pos Nat.one_pos⟩
          have hlast_eq : g last = 1 := by
            have hprod1 : (∏ i ∈ Finset.univ.erase last, g i) = 1 := by
              refine Finset.prod_eq_one fun i hi => hg_eq i ?_
              have hne := (Finset.mem_erase.mp hi).1
              have hlt : (i : ℕ) < a := i.isLt
              have hv : (i : ℕ) ≠ a - 1 := fun h => hne (Fin.ext h)
              omega
            have hsplit := Finset.mul_prod_erase Finset.univ g (Finset.mem_univ last)
            rw [hprod1, mul_one] at hsplit
            exact hsplit.trans hg_prod
          intro i
          by_cases hi : (i : ℕ) < a - 1
          · exact hg_eq i (hm_eq ▸ hi)
          · have hlt : (i : ℕ) < a := i.isLt
            have heqi : i = last := Fin.ext (show (i : ℕ) = (last : ℕ) by dsimp [last]; omega)
            rw [heqi, hlast_eq]
        let M_g : Matrix.SpecialLinearGroup (Fin a) ℂ :=
          ⟨Matrix.diagonal (fun i => (g i : ℂ)), by
            rw [Matrix.det_diagonal]; exact_mod_cast hg_prod⟩
        have heq : M_g = 1 := Subtype.ext (by simp [M_g, hg_all])
        have heq3 : (M_g,
            (1 : Matrix.SpecialLinearGroup (Fin b) ℂ),
            (1 : Matrix.SpecialLinearGroup (Fin c) ℂ)) = 1 :=
          Prod.ext heq rfl
        change evalPoly3 Q (slAction3 (M_g, 1, 1) S) = evalPoly3 Q S
        rw [heq3, slAction3_one]
      | succ rem ih =>
        intro k hk g hg_pos hg_prod hg_eq
        have hk_lt : k < a := by omega
        let kf : Fin a := ⟨k, hk_lt⟩
        have hkf : (kf : ℕ) + 1 < a := by dsimp only [kf]; omega
        let g' : Fin a → ℝ := fun i =>
          if i = kf then 1 else if (i : ℕ) = a - 1 then g i * g kf else g i
        have hg'_pos : ∀ i, 0 < g' i := fun i => by
          have hi := hg_pos i
          have hkf_pos := hg_pos kf
          dsimp only [g']; split_ifs <;> positivity
        have hkf_ne_last : (kf : ℕ) ≠ a - 1 := by dsimp only [kf]; omega
        have hg'_prod : ∏ i, g' i = 1 := by
          let last : Fin a := ⟨a - 1, Nat.sub_lt ha_pos Nat.one_pos⟩
          have hne : kf ≠ last := fun h => hkf_ne_last (congrArg Fin.val h)
          have hlast_eq : ∀ i : Fin a, ((i : ℕ) = a - 1) ↔ i = last := fun i =>
            ⟨fun h => Fin.ext h, fun h => by subst h; rfl⟩
          simp_rw [g', hlast_eq]
          rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin a => i = kf ∨
            i = last)]
          have hfil : Finset.univ.filter (fun i : Fin a => i = kf ∨ i = last) = {kf, last} := by
            ext i; simp
          have h1 : (∏ i ∈ Finset.univ.filter (fun i : Fin a => i = kf ∨ i = last),
              if i = kf then 1 else if i = last then g i * g kf else g i) =
              g kf * g last := by
            simp only [hfil, Finset.prod_pair hne, ↓reduceIte, hne.symm]
            ring
          have h2 : (∏ i ∈ Finset.univ.filter (fun i : Fin a => ¬ (i = kf ∨ i = last)),
              if i = kf then 1 else if i = last then g i * g kf else g i) =
              ∏ i ∈ Finset.univ.filter (fun i : Fin a => ¬ (i = kf ∨ i = last)), g i := by
            refine Finset.prod_congr rfl fun i hi => ?_
            have hni := (Finset.mem_filter.mp hi).2
            push Not at hni
            simp [hni.1, hni.2]
          rw [h1, h2]
          rw [← Finset.prod_pair hne (f := g), ← hfil]
          exact Finset.prod_filter_mul_prod_filter_not Finset.univ
            (fun i : Fin a => i = kf ∨ i = last) g |>.trans hg_prod
        have hg'_eq : ∀ i : Fin a, (i : ℕ) < k + 1 → g' i = 1 := by
          intro i hi
          dsimp only [g']
          split_ifs with h1 h2
          · rfl
          · exfalso; omega
          · exact hg_eq i (by
              have hne : (i : ℕ) ≠ k := fun h => h1 (Fin.ext h)
              omega)
        let D_mat : Matrix.SpecialLinearGroup (Fin a) ℂ :=
          ⟨Matrix.diagonal (fun i => (g i : ℂ)), by
            rw [Matrix.det_diagonal]; exact_mod_cast hg_prod⟩
        let D'_mat : Matrix.SpecialLinearGroup (Fin a) ℂ :=
          ⟨Matrix.diagonal (fun i => (g' i : ℂ)), by
            rw [Matrix.det_diagonal]; exact_mod_cast hg'_prod⟩
        let P_mat := diagPairSL kf hkf (g kf : ℂ)
          (Complex.ofReal_ne_zero.mpr (ne_of_gt (hg_pos kf)))
        have hD_eq : D_mat = P_mat * D'_mat := by
          ext i j
          change D_mat.1 i j = (P_mat.1 * D'_mat.1) i j
          simp only [D_mat, P_mat, D'_mat, diagPairSL, Matrix.diagonal_mul_diagonal,
            Matrix.diagonal_apply]
          by_cases hij : i = j
          · subst hij
            simp only [↓reduceIte, g']
            split_ifs with h1 h2
            · simp [h1]
            · have gk_ne : (g kf : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (hg_pos kf))
              push_cast; field_simp [gk_ne]
            · simp
          · simp [hij]
        rw [show (⟨Matrix.diagonal (fun i => (g i : ℂ)), _⟩ :
            Matrix.SpecialLinearGroup (Fin a) ℂ) = D_mat from rfl, hD_eq]
        have hmul : slAction3 (P_mat * D'_mat, 1, 1) S =
            slAction3 (P_mat, 1, 1) (slAction3 (D'_mat, 1, 1) S) := by
          rw [← slAction3_mul]; simp
        rw [hmul, slInvariant_diagPair_of_homogeneous_su3 hQ_hom hQ kf hkf (g kf) (hg_pos kf)]
        exact ih (k + 1) (by omega) g' hg'_pos hg'_prod hg'_eq
    exact hind (a - 1) 0 (Nat.zero_add _) f hf_pos hf_prod
      fun i hi => absurd hi (Nat.not_lt_zero _)

private theorem exists_su_svd_sl {n : ℕ} (hn : 0 < n)
    (A : Matrix.SpecialLinearGroup (Fin n) ℂ) :
    ∃ (U V : Matrix.specialUnitaryGroup (Fin n) ℂ) (d : Fin n → ℝ),
      (∀ i, 0 < d i) ∧ (∏ i, d i = 1) ∧
      A.1 = U.1 * Matrix.diagonal (fun i => (d i : ℂ)) * V.1 := by
  rcases exists_svd_sl A with ⟨U₀, V₀, d, hU₀, hV₀, hd_pos, hd_prod, hfac⟩
  let z0 : ℂ := V₀.det
  have hz0_norm : z0 * star z0 = 1 := by
    dsimp only [z0]
    rw [← Matrix.det_conjTranspose, ← Matrix.det_mul,
      mul_conjTranspose_eq_one_of_conjTranspose_mul_eq_one hV₀, Matrix.det_one]
  have hz0_ne : z0 ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at hz0_norm
    exact zero_ne_one hz0_norm
  let idx0 : Fin n := ⟨0, hn⟩
  let E : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.diagonal (Function.update (fun _ : Fin n => (1 : ℂ)) idx0 z0⁻¹)
  have hE_det : E.det = z0⁻¹ := by
    rw [Matrix.det_diagonal]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ idx0)]
    have hrest : ∏ i ∈ Finset.univ.erase idx0,
        Function.update (fun _ : Fin n => (1 : ℂ)) idx0 z0⁻¹ i = 1 := by
      refine Finset.prod_eq_one fun i hi => ?_
      rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
    rw [Function.update_self, hrest, mul_one]
  have hE_unit : Eᴴ * E = 1 := by
    dsimp only [E]
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    ext i j
    simp only [Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      by_cases hi : i = idx0
      · subst hi
        rw [Pi.star_apply, Function.update_self, star_inv₀, ← mul_inv_rev,
          hz0_norm, inv_one]
      · simp [Function.update_of_ne hi]
    · simp [hij]
  have hE_unit2 : E * Eᴴ = 1 := mul_conjTranspose_eq_one_of_conjTranspose_mul_eq_one hE_unit
  let V₁ : Matrix (Fin n) (Fin n) ℂ := Eᴴ * V₀ᴴ
  have hV₁_unit : V₁ ∈ Matrix.unitaryGroup (Fin n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    calc
      star V₁ * V₁ = (V₀ * E) * (Eᴴ * V₀ᴴ) := by
          simp [V₁, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul]
      _ = V₀ * (E * Eᴴ) * V₀ᴴ := by simp only [Matrix.mul_assoc]
      _ = V₀ * V₀ᴴ := by rw [hE_unit2, Matrix.mul_one]
      _ = 1 := mul_conjTranspose_eq_one_of_conjTranspose_mul_eq_one hV₀
  have hV₁_det : V₁.det = 1 := by
    dsimp only [V₁]
    rw [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_conjTranspose, hE_det]
    change (starRingEnd ℂ) z0⁻¹ * (starRingEnd ℂ) z0 = 1
    rw [← map_mul, inv_mul_cancel₀ hz0_ne, map_one]
  let U₁ : Matrix (Fin n) (Fin n) ℂ := U₀ * E
  have hU₁_unit : U₁ ∈ Matrix.unitaryGroup (Fin n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    calc
      star U₁ * U₁ = Eᴴ * (U₀ᴴ * U₀) * E := by
          simp only [U₁, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = Eᴴ * E := by rw [hU₀, Matrix.mul_one]
      _ = 1 := hE_unit
  have hfac₁ : A.1 = U₁ * Matrix.diagonal (fun i => (d i : ℂ)) * V₁ := by
    have hcomm : E * Matrix.diagonal (fun i => (d i : ℂ)) * Eᴴ =
        Matrix.diagonal (fun i => (d i : ℂ)) := by
      dsimp only [E]
      rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
        Matrix.diagonal_mul_diagonal]
      ext i j
      simp only [Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte]
        by_cases hi : i = idx0
        · subst hi
          simp only [Function.update_self]
          calc
            z0⁻¹ * (d idx0 : ℂ) * star z0⁻¹
                = (d idx0 : ℂ) * (star z0 * z0)⁻¹ := by rw [star_inv₀, mul_inv_rev]; ring
            _ = (d idx0 : ℂ) := by rw [mul_comm (star z0) z0, hz0_norm, inv_one, mul_one]
        · simp [Function.update_of_ne hi]
      · simp [hij]
    calc
      A.1 = U₀ * Matrix.diagonal (fun i => (d i : ℂ)) * V₀ᴴ := hfac
      _ = U₀ * (E * Matrix.diagonal (fun i => (d i : ℂ)) * Eᴴ) * V₀ᴴ := by rw [hcomm]
      _ = (U₀ * E) * Matrix.diagonal (fun i => (d i : ℂ)) * (Eᴴ * V₀ᴴ) := by
          simp only [Matrix.mul_assoc]
  have hU₁_det : U₁.det = 1 := by
    have hdetA : A.1.det = 1 := A.prop
    have hdetD : (Matrix.diagonal (fun i => (d i : ℂ))).det = 1 := by
      rw [Matrix.det_diagonal]; exact_mod_cast hd_prod
    have h := congrArg Matrix.det hfac₁
    rw [hdetA, Matrix.det_mul, Matrix.det_mul, hdetD, hV₁_det, mul_one, mul_one] at h
    exact h.symm
  exact ⟨⟨U₁, hU₁_unit, hU₁_det⟩, ⟨V₁, hV₁_unit, hV₁_det⟩, d, hd_pos, hd_prod, hfac₁⟩

private theorem slInvariant_mode1_of_homogeneous_su3 {a b c d : ℕ}
    {Q : MvPolynomial (Fin a × Fin b × Fin c) ℂ} (hQ_hom : Q.IsHomogeneous d)
    (hQ : ∀ (u : SU3 a b c) (S : Tensor3 a b c),
      evalPoly3 Q (slAction3 (su3ToSL3 u) S) = evalPoly3 Q S)
    (g₁ : Matrix.SpecialLinearGroup (Fin a) ℂ) (S : Tensor3 a b c) :
    evalPoly3 Q (slAction3 (g₁, 1, 1) S) = evalPoly3 Q S := by
  rcases Nat.eq_zero_or_pos a with rfl | ha_pos
  · have hg1 : g₁ = 1 := by ext i; exact absurd i.isLt (Nat.not_lt_zero _)
    have hg1' : (g₁, (1 : Matrix.SpecialLinearGroup (Fin b) ℂ),
        (1 : Matrix.SpecialLinearGroup (Fin c) ℂ)) = 1 := by
      ext <;> simp [hg1]
    rw [hg1', slAction3_one]
  · rcases exists_su_svd_sl ha_pos g₁ with ⟨U, V, dd, hd_pos, hd_prod, hfac⟩
    let D : Matrix.SpecialLinearGroup (Fin a) ℂ :=
      ⟨Matrix.diagonal (fun i => (dd i : ℂ)), by
        rw [Matrix.det_diagonal]; exact_mod_cast hd_prod⟩
    have hg_eq : (g₁, (1 : Matrix.SpecialLinearGroup (Fin b) ℂ),
        (1 : Matrix.SpecialLinearGroup (Fin c) ℂ)) =
        su3ToSL3 (U, 1, 1) * (D, 1, 1) * su3ToSL3 (V, 1, 1) := by
      refine Prod.ext (Subtype.ext ?_) (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
      · exact hfac
      · change (1 : Matrix (Fin b) (Fin b) ℂ) = 1 * 1 * 1; simp
      · change (1 : Matrix (Fin c) (Fin c) ℂ) = 1 * 1 * 1; simp
    rw [hg_eq, slAction3_mul, slAction3_mul, hQ (U, 1, 1),
      slInvariant_diag_of_homogeneous_su3_mode1 hQ_hom hQ dd hd_pos hd_prod, hQ (V, 1, 1)]

private theorem isSLInvariantPoly3_of_su3_invariant {a b c : ℕ}
    {Q : MvPolynomial (Fin a × Fin b × Fin c) ℂ}
    (hQ_hom : ∃ d, Q.IsHomogeneous d)
    (hQ : ∀ (u : SU3 a b c) (S : Tensor3 a b c),
      evalPoly3 Q (slAction3 (su3ToSL3 u) S) = evalPoly3 Q S) :
    IsSLInvariantPoly3 Q := by
  rcases hQ_hom with ⟨d, hd⟩
  have hm1 : ∀ (g₁ : Matrix.SpecialLinearGroup (Fin a) ℂ) (S : Tensor3 a b c),
      evalPoly3 Q (slAction3 (g₁, 1, 1) S) = evalPoly3 Q S :=
    slInvariant_mode1_of_homogeneous_su3 hd hQ
  let e12 : (Fin a × Fin b × Fin c) ≃ (Fin b × Fin a × Fin c) :=
    { toFun := fun p => (p.2.1, p.1, p.2.2)
      invFun := fun p => (p.2.1, p.1, p.2.2)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  let Q12 : MvPolynomial (Fin b × Fin a × Fin c) ℂ := MvPolynomial.rename e12 Q
  have hQ12_hom : Q12.IsHomogeneous d := hd.rename_isHomogeneous
  let swapT12 {x y z : ℕ} (R : Tensor3 x y z) : Tensor3 y x z := fun j i k => R i j k
  have heval12 : ∀ R : Tensor3 a b c, evalPoly3 Q12 (swapT12 R) = evalPoly3 Q R := by
    intro R
    simp only [evalPoly3_eq, Q12, MvPolynomial.eval_rename]
    rfl
  have hQ12_su : ∀ (u : SU3 b a c) (R : Tensor3 b a c),
      evalPoly3 Q12 (slAction3 (su3ToSL3 u) R) = evalPoly3 Q12 R := by
    intro u R
    have hsw : slAction3 (su3ToSL3 u) R =
      swapT12 (slAction3 (su3ToSL3 (u.2.1, u.1, u.2.2)) (swapT12 R)) := by
      ext j i k
      simp only [slAction3_apply, map3_apply, swapT12, su3ToSL3]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => by ring
    rw [hsw, heval12, hQ (u.2.1, u.1, u.2.2) (swapT12 R)]
    have hsw2 : R = swapT12 (swapT12 R) := rfl
    conv_rhs => rw [hsw2, heval12]
  have hm2 : ∀ (g₂ : Matrix.SpecialLinearGroup (Fin b) ℂ) (S : Tensor3 a b c),
      evalPoly3 Q (slAction3 (1, g₂, 1) S) = evalPoly3 Q S := by
    intro g₂ S
    have h1 := slInvariant_mode1_of_homogeneous_su3 hQ12_hom hQ12_su g₂ (swapT12 S)
    have hsw : slAction3 (g₂, (1 : Matrix.SpecialLinearGroup (Fin a) ℂ),
        (1 : Matrix.SpecialLinearGroup (Fin c) ℂ)) (swapT12 S) =
        swapT12 (slAction3 (1, g₂, 1) S) := by
      ext j i k
      simp only [slAction3_apply, map3_apply, swapT12]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => by ring
    rw [hsw, heval12, heval12] at h1
    exact h1
  let e13 : (Fin a × Fin b × Fin c) ≃ (Fin c × Fin b × Fin a) :=
    { toFun := fun p => (p.2.2, p.2.1, p.1)
      invFun := fun p => (p.2.2, p.2.1, p.1)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  let Q13 : MvPolynomial (Fin c × Fin b × Fin a) ℂ := MvPolynomial.rename e13 Q
  have hQ13_hom : Q13.IsHomogeneous d := hd.rename_isHomogeneous
  let swapT13 {x y z : ℕ} (R : Tensor3 x y z) : Tensor3 z y x := fun k j i => R i j k
  have heval13 : ∀ R : Tensor3 a b c, evalPoly3 Q13 (swapT13 R) = evalPoly3 Q R := by
    intro R
    simp only [evalPoly3_eq, Q13, MvPolynomial.eval_rename]
    rfl
  have hQ13_su : ∀ (u : SU3 c b a) (R : Tensor3 c b a),
      evalPoly3 Q13 (slAction3 (su3ToSL3 u) R) = evalPoly3 Q13 R := by
    intro u R
    have hsw : slAction3 (su3ToSL3 u) R =
      swapT13 (slAction3 (su3ToSL3 (u.2.2, u.2.1, u.1)) (swapT13 R)) := by
      ext k j i
      simp only [slAction3_apply, map3_apply, swapT13, su3ToSL3]
      calc
        ∑ k' : Fin c, ∑ j' : Fin b, ∑ i' : Fin a,
            u.1.1 k k' * u.2.1.1 j j' * u.2.2.1 i i' * R k' j' i'
            = ∑ k' : Fin c, ∑ i' : Fin a, ∑ j' : Fin b,
                u.2.2.1 i i' * u.2.1.1 j j' * u.1.1 k k' * R k' j' i' :=
              Finset.sum_congr rfl fun _ _ => by
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
        _ = ∑ i' : Fin a, ∑ k' : Fin c, ∑ j' : Fin b,
                u.2.2.1 i i' * u.2.1.1 j j' * u.1.1 k k' * R k' j' i' := Finset.sum_comm
        _ = ∑ i' : Fin a, ∑ j' : Fin b, ∑ k' : Fin c,
                u.2.2.1 i i' * u.2.1.1 j j' * u.1.1 k k' * R k' j' i' :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hsw, heval13, hQ (u.2.2, u.2.1, u.1) (swapT13 R)]
    have hsw2 : R = swapT13 (swapT13 R) := rfl
    conv_rhs => rw [hsw2, heval13]
  have hm3 : ∀ (g₃ : Matrix.SpecialLinearGroup (Fin c) ℂ) (S : Tensor3 a b c),
      evalPoly3 Q (slAction3 (1, 1, g₃) S) = evalPoly3 Q S := by
    intro g₃ S
    have h1 := slInvariant_mode1_of_homogeneous_su3 hQ13_hom hQ13_su g₃ (swapT13 S)
    have hsw : slAction3 (g₃, (1 : Matrix.SpecialLinearGroup (Fin b) ℂ),
        (1 : Matrix.SpecialLinearGroup (Fin a) ℂ)) (swapT13 S) =
        swapT13 (slAction3 (1, 1, g₃) S) := by
      ext k j i
      simp only [slAction3_apply, map3_apply, swapT13]
      calc
        ∑ k' : Fin c, ∑ j' : Fin b, ∑ i' : Fin a,
            g₃.1 k k' * (1 : Matrix (Fin b) (Fin b) ℂ) j j' *
              (1 : Matrix (Fin a) (Fin a) ℂ) i i' * S i' j' k'
            = ∑ k' : Fin c, ∑ i' : Fin a, ∑ j' : Fin b,
                (1 : Matrix (Fin a) (Fin a) ℂ) i i' *
                  (1 : Matrix (Fin b) (Fin b) ℂ) j j' * g₃.1 k k' * S i' j' k' :=
              Finset.sum_congr rfl fun _ _ => by
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
        _ = ∑ i' : Fin a, ∑ k' : Fin c, ∑ j' : Fin b,
                (1 : Matrix (Fin a) (Fin a) ℂ) i i' *
                  (1 : Matrix (Fin b) (Fin b) ℂ) j j' * g₃.1 k k' * S i' j' k' := Finset.sum_comm
        _ = ∑ i' : Fin a, ∑ j' : Fin b, ∑ k' : Fin c,
                (1 : Matrix (Fin a) (Fin a) ℂ) i i' *
                  (1 : Matrix (Fin b) (Fin b) ℂ) j j' * g₃.1 k k' * S i' j' k' :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hsw, heval13, heval13] at h1
    exact h1
  intro g T
  have hg_split : g = (g.1, 1, 1) * (1, g.2.1, 1) * (1, 1, g.2.2) := by
    ext <;> simp
  rw [hg_split, slAction3_mul, slAction3_mul, hm1, hm2, hm3]

end SUHaar

/-! ### Main Theorems: Null Cone Criterion (Theorem 2.1) and Orbit Border (Lemma 3.4) -/

/-- Hilbert-Mumford null cone criterion over `ℂ` (Theorem 2.1): a tensor `T` is `SL`-unstable
(`0 ∈ closure (SL · T)`) if and only if every positive-degree homogeneous `SL`-invariant
polynomial vanishes on `T`. -/
theorem proposition_tensor_null_cone {a b c : ℕ} (T : Tensor3 a b c) :
    IsSLUnstable3 T ↔
      ∀ (d : ℕ) (P : MvPolynomial (Fin a × Fin b × Fin c) ℂ),
        0 < d → P.IsHomogeneous d → IsSLInvariantPoly3 P → evalPoly3 P T = 0 := by
  constructor
  · intro hT d P hd hhom hinv
    have hconst : slOrbit3 T ⊆ {S : Tensor3 a b c | evalPoly3 P S = evalPoly3 P T} := by
      rintro _ ⟨g, rfl⟩
      exact hinv g T
    have hcl : closure (slOrbit3 T) ⊆ {S : Tensor3 a b c | evalPoly3 P S = evalPoly3 P T} :=
      closure_minimal hconst (isClosed_eq (continuous_evalPoly3 P) continuous_const)
    have h0 : evalPoly3 P 0 = evalPoly3 P T := hcl hT
    rw [evalPoly3_zero_of_isHomogeneous hd hhom] at h0
    exact h0.symm
  · intro hvan
    by_contra hss
    change IsSLSemistable3 T at hss
    rcases exists_sl_poly_of_isSLSemistable3 hss with ⟨P, hP0, hPT⟩
    rcases exists_su3_invariant_poly P T hP0 hPT with ⟨Q, hQ0, hQT, hQ_su⟩
    have hQ_0_comp : evalPoly3 (Q.homogeneousComponent 0) T = 0 := by
      have hconst := MvPolynomial.homogeneousComponent_zero (φ := Q)
      have hc0 : Q.coeff 0 = 0 :=
        (MvPolynomial.constantCoeff_eq Q).symm.trans (by
          simpa [evalPoly3_eq, MvPolynomial.eval_zero] using hQ0)
      rw [hconst, hc0, map_zero, evalPoly3_eq, map_zero]
    have hsum : (∑ d ∈ Finset.range (Q.totalDegree + 1),
        evalPoly3 (Q.homogeneousComponent d) T) = 1 := by
      rw [← hQT]
      conv_rhs => rw [← Q.sum_homogeneousComponent]
      simp [evalPoly3_eq, map_sum]
    have hpos_sum : (∑ d ∈ (Finset.range (Q.totalDegree + 1)).erase 0,
        evalPoly3 (Q.homogeneousComponent d) T) = 1 := by
      have h0mem : 0 ∈ Finset.range (Q.totalDegree + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
      have hsplit := Finset.add_sum_erase (Finset.range (Q.totalDegree + 1))
        (fun d => evalPoly3 (Q.homogeneousComponent d) T) h0mem
      rw [hQ_0_comp, zero_add] at hsplit
      exact hsplit.trans hsum
    have hex : ∃ d ∈ (Finset.range (Q.totalDegree + 1)).erase 0,
        evalPoly3 (Q.homogeneousComponent d) T ≠ 0 := by
      by_contra h0
      push Not at h0
      rw [Finset.sum_eq_zero h0] at hpos_sum
      exact zero_ne_one hpos_sum
    rcases hex with ⟨d, hd_mem, hd_ne⟩
    have hd_pos : 0 < d := Nat.pos_of_ne_zero (Finset.mem_erase.mp hd_mem).1
    have hhom_d : (Q.homogeneousComponent d).IsHomogeneous d :=
      Q.homogeneousComponent_isHomogeneous d
    have hinv_d : IsSLInvariantPoly3 (Q.homogeneousComponent d) :=
      isSLInvariantPoly3_of_su3_invariant ⟨d, hhom_d⟩ (fun u S =>
        homogeneousComponent_su3_invariant hQ_su u S)
    exact hd_ne (hvan d (Q.homogeneousComponent d) hd_pos hhom_d hinv_d)

/-- If `S` has a closed `SL`-orbit (`IsSLPolystable3 S`), then every tensor in the orbit border
`closure (GL · S) \ (GL · S)` is `SL`-unstable (Lemma 3.4). -/
theorem lemma_orbit_border {a b c : ℕ} {S : Tensor3 a b c}
    (hS : IsSLPolystable3 S) :
    ∀ R ∈ closure (glOrbit3 S) \ glOrbit3 S, IsSLUnstable3 R := by
  rintro R ⟨hR_cl, hR_not⟩
  rw [proposition_tensor_null_cone]
  intro d P hd hhom hinv
  by_cases hdim : a = 0 ∨ b = 0 ∨ c = 0
  · have hR0 : R = 0 := by
      ext i j k
      rcases hdim with rfl | rfl | rfl
      · exact absurd i.isLt (Nat.not_lt_zero _)
      · exact absurd j.isLt (Nat.not_lt_zero _)
      · exact absurd k.isLt (Nat.not_lt_zero _)
    rw [hR0]
    exact evalPoly3_zero_of_isHomogeneous hd hhom
  push Not at hdim
  rcases hdim with ⟨ha, hb, hc⟩
  have ha_pos : 0 < a := Nat.pos_of_ne_zero ha
  have hb_pos : 0 < b := Nat.pos_of_ne_zero hb
  have hc_pos : 0 < c := Nat.pos_of_ne_zero hc
  have hfactor : ∀ g : GL3 a b c, ∃ (t : ℂ) (h : SL3 a b c),
      glAction3 g S = t • slAction3 h S := by
    intro g
    rcases IsAlgClosed.exists_pow_nat_eq g.1.1.det ha_pos with ⟨α, hα⟩
    rcases IsAlgClosed.exists_pow_nat_eq g.2.1.1.det hb_pos with ⟨β, hβ⟩
    rcases IsAlgClosed.exists_pow_nat_eq g.2.2.1.det hc_pos with ⟨γ, hγ⟩
    have hα_ne : α ≠ 0 := fun h0 => by
      rw [h0, zero_pow ha] at hα
      exact (Matrix.GeneralLinearGroup.det_ne_zero g.1) hα.symm
    have hβ_ne : β ≠ 0 := fun h0 => by
      rw [h0, zero_pow hb] at hβ
      exact (Matrix.GeneralLinearGroup.det_ne_zero g.2.1) hβ.symm
    have hγ_ne : γ ≠ 0 := fun h0 => by
      rw [h0, zero_pow hc] at hγ
      exact (Matrix.GeneralLinearGroup.det_ne_zero g.2.2) hγ.symm
    let h₁ : Matrix.SpecialLinearGroup (Fin a) ℂ :=
      ⟨α⁻¹ • g.1.1, by
        rw [Matrix.det_smul, Fintype.card_fin, ← hα, inv_pow, inv_mul_cancel₀
          (pow_ne_zero a hα_ne)]⟩
    let h₂ : Matrix.SpecialLinearGroup (Fin b) ℂ :=
      ⟨β⁻¹ • g.2.1.1, by
        rw [Matrix.det_smul, Fintype.card_fin, ← hβ, inv_pow, inv_mul_cancel₀
          (pow_ne_zero b hβ_ne)]⟩
    let h₃ : Matrix.SpecialLinearGroup (Fin c) ℂ :=
      ⟨γ⁻¹ • g.2.2.1, by
        rw [Matrix.det_smul, Fintype.card_fin, ← hγ, inv_pow, inv_mul_cancel₀
          (pow_ne_zero c hγ_ne)]⟩
    refine ⟨α * β * γ, (h₁, h₂, h₃), ?_⟩
    ext i' j' k'
    simp only [glAction3_apply, slAction3_apply, map3_apply, Pi.smul_apply, smul_eq_mul,
      h₁, h₂, h₃, Matrix.smul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => ?_
    have h1 : α * α⁻¹ = 1 := mul_inv_cancel₀ hα_ne
    have h2 : β * β⁻¹ = 1 := mul_inv_cancel₀ hβ_ne
    have h3 : γ * γ⁻¹ = 1 := mul_inv_cancel₀ hγ_ne
    calc
      g.1.1 i' i * g.2.1.1 j' j * g.2.2.1 k' k * S i j k
          = (α * α⁻¹) * (β * β⁻¹) * (γ * γ⁻¹) *
              (g.1.1 i' i * g.2.1.1 j' j * g.2.2.1 k' k * S i j k) := by
            rw [h1, h2, h3, one_mul, one_mul, one_mul]
      _ = α * β * γ * (α⁻¹ * g.1.1 i' i * (β⁻¹ * g.2.1.1 j' j) *
            (γ⁻¹ * g.2.2.1 k' k) * S i j k) := by ring
  by_cases hPS : evalPoly3 P S = 0
  · have hvan : glOrbit3 S ⊆ {Q : Tensor3 a b c | evalPoly3 P Q = 0} := by
      rintro _ ⟨g, rfl⟩
      change evalPoly3 P (glAction3 g S) = 0
      rcases hfactor g with ⟨t, h, heq⟩
      rw [heq, evalPoly3_smul_homogeneous hhom, hinv h S, hPS, mul_zero]
    exact (closure_minimal hvan (isClosed_eq (continuous_evalPoly3 P) continuous_const)) hR_cl
  · rcases mem_closure_iff_seq_limit.mp hR_cl with ⟨x, hx_mem, hx_lim⟩
    choose gseq hgseq using hx_mem
    have hfac_n : ∀ n : ℕ, ∃ t : ℂ, ∃ h : SL3 a b c, x n = t • slAction3 h S := fun n => by
      rw [← hgseq n]; exact hfactor (gseq n)
    choose t h h_eq using hfac_n
    have hPx_lim : Tendsto (fun n => evalPoly3 P (x n)) atTop (𝓝 (evalPoly3 P R)) :=
      (continuous_evalPoly3 P).continuousAt.tendsto.comp hx_lim
    have ht_pow_lim : Tendsto (fun n => (t n) ^ d * evalPoly3 P S) atTop
        (𝓝 (evalPoly3 P R)) := by
      refine hPx_lim.congr fun n => ?_
      rw [h_eq n, evalPoly3_smul_homogeneous hhom, hinv (h n) S]
    have htd_lim : Tendsto (fun n => (t n) ^ d) atTop
        (𝓝 (evalPoly3 P R / evalPoly3 P S)) := by
      simpa [mul_div_cancel_right₀ _ hPS] using ht_pow_lim.div_const (evalPoly3 P S)
    have hbdd_pow : ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, ‖(t n) ^ d‖ ≤ M := by
      have hnorm_lim := htd_lim.norm
      rcases Metric.tendsto_atTop.mp hnorm_lim 1 zero_lt_one with ⟨N, hN⟩
      let Sfin := Finset.image (fun n => ‖(t n) ^ d‖) (Finset.range (N + 1))
      let M := max (‖evalPoly3 P R / evalPoly3 P S‖ + 1) (Sfin.sup' ⟨‖(t 0) ^ d‖,
        Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.succ_pos _))⟩ id)
      refine ⟨M, le_trans (by positivity) (le_max_left _ _), fun n => ?_⟩
      by_cases hn : n ≤ N
      · exact le_trans (Finset.le_sup' id (Finset.mem_image_of_mem (fun k => ‖(t k) ^ d‖)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)))) (le_max_right _ _)
      · have hdist := hN n (Nat.le_of_not_ge hn)
        rw [Real.dist_eq, abs_lt] at hdist
        exact le_trans (by linarith) (le_max_left _ _)
    rcases hbdd_pow with ⟨M, _, hM_bound⟩
    let K : ℝ := max 1 M
    have ht_bdd : ∀ n : ℕ, t n ∈ Metric.closedBall (0 : ℂ) K := by
      intro n
      rw [Metric.mem_closedBall, dist_zero_right]
      by_cases h1 : ‖t n‖ ≤ 1
      · exact h1.trans (le_max_left _ _)
      · push Not at h1
        have hle : ‖t n‖ ≤ ‖t n‖ ^ d := by
          calc ‖t n‖ = ‖t n‖ ^ 1 := (pow_one _).symm
          _ ≤ ‖t n‖ ^ d := pow_le_pow_right₀ (le_of_lt h1) hd
        have hbound : ‖t n‖ ^ d ≤ M := by simpa only [norm_pow] using hM_bound n
        exact hle.trans (hbound.trans (le_max_right _ _))
    rcases (isCompact_closedBall (0 : ℂ) K).tendsto_subseq ht_bdd with
      ⟨t₀, _, φ, hφ_mono, hφ_lim⟩
    have ht0_zero : t₀ = 0 := by
      by_contra ht0_ne
      have hev_ne : ∀ᶠ n in atTop, t (φ n) ≠ 0 := hφ_lim.eventually_ne ht0_ne
      have hsub_lim : Tendsto (fun n => slAction3 (h (φ n)) S) atTop (𝓝 (t₀⁻¹ • R)) := by
        have hinv_t : Tendsto (fun n => (t (φ n))⁻¹) atTop (𝓝 t₀⁻¹) := hφ_lim.inv₀ ht0_ne
        have hsmul := hinv_t.smul (hx_lim.comp hφ_mono.tendsto_atTop)
        refine hsmul.congr' (hev_ne.mono fun n ht_ne => ?_)
        dsimp only
        rw [Function.comp_apply, h_eq (φ n), smul_smul, inv_mul_cancel₀ ht_ne, one_smul]
      have hmem_cl : t₀⁻¹ • R ∈ closure (slOrbit3 S) :=
        mem_closure_of_tendsto hsub_lim (Eventually.of_forall fun n => ⟨h (φ n), rfl⟩)
      rw [hS.closure_eq] at hmem_cl
      rcases hmem_cl with ⟨h_inf, hh_eq⟩
      apply hR_not
      let A_t : Matrix.GeneralLinearGroup (Fin a) ℂ :=
        Matrix.GeneralLinearGroup.mkOfDetNeZero (t₀ • h_inf.1.1) (by
          rw [Matrix.det_smul, Fintype.card_fin, h_inf.1.prop, mul_one]
          exact pow_ne_zero a ht0_ne)
      let B_inf : Matrix.GeneralLinearGroup (Fin b) ℂ :=
        Matrix.GeneralLinearGroup.mkOfDetNeZero h_inf.2.1.1
          (by rw [h_inf.2.1.prop]; exact one_ne_zero)
      let C_inf : Matrix.GeneralLinearGroup (Fin c) ℂ :=
        Matrix.GeneralLinearGroup.mkOfDetNeZero h_inf.2.2.1
          (by rw [h_inf.2.2.prop]; exact one_ne_zero)
      refine ⟨(A_t, B_inf, C_inf), ?_⟩
      dsimp only at hh_eq
      have hR_eq : R = t₀ • slAction3 h_inf S := by
        rw [hh_eq, smul_smul, mul_inv_cancel₀ ht0_ne, one_smul]
      rw [hR_eq]
      have hA : (A_t : Matrix (Fin a) (Fin a) ℂ) = t₀ • h_inf.1.1 := rfl
      have hB : (B_inf : Matrix (Fin b) (Fin b) ℂ) = h_inf.2.1.1 := rfl
      have hC : (C_inf : Matrix (Fin c) (Fin c) ℂ) = h_inf.2.2.1 := rfl
      ext i' j' k'
      simp only [glAction3_apply, slAction3_apply, map3_apply, hA, hB, hC,
        Matrix.smul_apply, smul_eq_mul, Pi.smul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => by ring
    rw [ht0_zero] at hφ_lim
    have hlim_pow : Tendsto (fun n => (t (φ n)) ^ d) atTop (𝓝 (0 ^ d)) := hφ_lim.pow d
    rw [zero_pow (Nat.ne_of_gt hd)] at hlim_pow
    have hlim_sub := htd_lim.comp hφ_mono.tendsto_atTop
    have heq0 := tendsto_nhds_unique hlim_sub hlim_pow
    exact (div_eq_zero_iff.mp heq0).resolve_right hPS

end Papers.arxiv_2503_22633
