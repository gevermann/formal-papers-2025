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
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.FiniteType

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.MetricSpace.Basic

/-!
# Euclidean Closure of Principal Open Subsets of Affine Varieties over `ℂ`

This module proves that any non-empty principal Zariski open subset `V(I) \ V(h)` of an
irreducible complex affine variety `V(I)` passing through the origin contains the origin in
its Euclidean closure, together with the maximal-ideal Nullstellensatz specialization helper.
-/

public section

namespace Papers.arxiv_2503_22633

open Filter Metric Topology MvPolynomial

/-- Every maximal ideal of a finitely generated `ℂ`-algebra is the kernel of a `ℂ`-algebra
homomorphism into `ℂ`. -/
theorem algHom_of_isMaximal_of_finiteType {R : Type*} [CommRing R] [Algebra ℂ R]
    [Algebra.FiniteType ℂ R] (M : Ideal R) [M.IsMaximal] :
    ∃ φ : R →ₐ[ℂ] ℂ, RingHom.ker φ.toRingHom = M := by
  let : Field (R ⧸ M) := Ideal.Quotient.field M
  have : Algebra.IsAlgebraic ℂ (R ⧸ M) := by
    have : Module.Finite ℂ (R ⧸ M) :=
      finite_of_finite_type_of_isJacobsonRing ℂ (R ⧸ M)
    exact Algebra.IsAlgebraic.of_finite ℂ (R ⧸ M)
  let ψ : (R ⧸ M) →ₐ[ℂ] ℂ := IsAlgClosed.lift
  let φ : R →ₐ[ℂ] ℂ := ψ.comp (Ideal.Quotient.mkₐ ℂ M)
  refine ⟨φ, ?_⟩
  ext x
  simp only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, φ,
    AlgHom.coe_comp, Function.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
  constructor
  · intro hx
    have hx0 : Ideal.Quotient.mk M x = 0 := ψ.injective (hx.trans (map_zero ψ).symm)
    exact Ideal.Quotient.eq_zero_iff_mem.mp hx0
  · intro hx
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]

/-- Root norm bound for monic polynomials over `ℂ`. -/
private theorem root_bound_of_monic_eval_eq_zero (p : Polynomial ℂ) (hp : p.Monic)
    {z : ℂ} (hz : p.eval z = 0) :
    ‖z‖ ≤ 1 + ∑ i ∈ Finset.range p.natDegree, ‖p.coeff i‖ := by
  by_cases hz1 : ‖z‖ ≤ 1
  · have hs : 0 ≤ ∑ i ∈ Finset.range p.natDegree, ‖p.coeff i‖ :=
      Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith
  · have hz_gt : 1 < ‖z‖ := lt_of_not_ge hz1
    have hdeg_pos : 0 < p.natDegree := by
      by_contra hd0
      have hd : p.natDegree = 0 := Nat.eq_zero_of_not_pos hd0
      have hp1 : p = 1 := Polynomial.eq_one_of_monic_natDegree_zero hp hd
      rw [hp1, Polynomial.eval_one] at hz
      exact one_ne_zero hz
    have heval : z ^ p.natDegree = -∑ i ∈ Finset.range p.natDegree, p.coeff i * z ^ i := by
      have hsum := p.eval_eq_sum_range z
      rw [hz, Finset.sum_range_succ, hp.coeff_natDegree, one_mul] at hsum
      exact eq_neg_of_add_eq_zero_right hsum.symm
    have hle : ‖z‖ ^ p.natDegree ≤
        (∑ i ∈ Finset.range p.natDegree, ‖p.coeff i‖) * ‖z‖ ^ (p.natDegree - 1) := by
      calc
        ‖z‖ ^ p.natDegree = ‖z ^ p.natDegree‖ := (norm_pow z _).symm
        _ = ‖∑ i ∈ Finset.range p.natDegree, p.coeff i * z ^ i‖ := by rw [heval, norm_neg]
        _ ≤ ∑ i ∈ Finset.range p.natDegree, ‖p.coeff i * z ^ i‖ := norm_sum_le _ _
        _ = ∑ i ∈ Finset.range p.natDegree, ‖p.coeff i‖ * ‖z‖ ^ i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [norm_mul, norm_pow]
        _ ≤ ∑ i ∈ Finset.range p.natDegree, ‖p.coeff i‖ * ‖z‖ ^ (p.natDegree - 1) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hil : i ≤ p.natDegree - 1 := Nat.le_pred_of_lt (Finset.mem_range.mp hi)
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (le_of_lt hz_gt) hil) (norm_nonneg _)
        _ = (∑ i ∈ Finset.range p.natDegree, ‖p.coeff i‖) * ‖z‖ ^ (p.natDegree - 1) := by
          rw [← Finset.sum_mul]
    have hpow : ‖z‖ ^ p.natDegree = ‖z‖ * ‖z‖ ^ (p.natDegree - 1) := by
      conv_lhs => rw [show p.natDegree = (p.natDegree - 1) + 1 by omega, pow_succ']
    have hpos : 0 < ‖z‖ ^ (p.natDegree - 1) := pow_pos (by linarith) _
    rw [hpow] at hle
    have hz_le := le_of_mul_le_mul_right hle hpos
    linarith

/-- Any monic polynomial over `ℂ` of positive degree has a root with
`‖z‖ ^ p.natDegree ≤ ‖p.coeff 0‖`. -/
private theorem exists_root_norm_pow_le_of_monic (p : Polynomial ℂ) (hp : p.Monic)
    (hdeg : 0 < p.natDegree) :
    ∃ z : ℂ, p.eval z = 0 ∧ ‖z‖ ^ p.natDegree ≤ ‖p.coeff 0‖ := by
  have hsplit : p.Splits := IsAlgClosed.splits p
  have hcard : p.roots.card = p.natDegree := hsplit.natDegree_eq_card_roots.symm
  have h0_eq : p.coeff 0 = (-1 : ℂ) ^ p.natDegree * p.roots.prod :=
    hsplit.coeff_zero_eq_prod_roots_of_monic hp
  have hnorm_prod : ∀ m : Multiset ℂ, ‖m.prod‖ = (m.map norm).prod := fun m => by
    induction m using Multiset.induction_on with
    | empty => simp
    | @cons a m ih => simp [ih]
  have hnorm0 : ‖p.coeff 0‖ = (p.roots.map norm).prod := by
    rw [h0_eq, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, hnorm_prod]
  have hne : p.roots ≠ 0 := by
    intro h0
    rw [h0, Multiset.card_zero] at hcard
    omega
  have hne_fin : p.roots.toFinset.Nonempty := Multiset.toFinset_nonempty.mpr hne
  obtain ⟨z, hz_mem_fin, hz_min_fin⟩ := Finset.exists_min_image p.roots.toFinset norm hne_fin
  have hz_mem : z ∈ p.roots := Multiset.mem_toFinset.mp hz_mem_fin
  have hz_min : ∀ w ∈ p.roots, ‖z‖ ≤ ‖w‖ := fun w hw =>
    hz_min_fin w (Multiset.mem_toFinset.mpr hw)
  refine ⟨z, (Polynomial.mem_roots hp.ne_zero).mp hz_mem, ?_⟩
  rw [hnorm0, ← hcard]
  have hprod_le : ∀ m : Multiset ℂ, (∀ w ∈ m, ‖z‖ ≤ ‖w‖) → ‖z‖ ^ m.card ≤ (m.map norm).prod := by
    intro m hm
    induction m using Multiset.induction_on with
    | empty => simp
    | @cons a m ih =>
      rw [Multiset.card_cons, pow_succ', Multiset.map_cons, Multiset.prod_cons]
      exact mul_le_mul (hm a (Multiset.mem_cons_self _ _))
        (ih fun w hw => hm w (Multiset.mem_cons_of_mem hw))
        (pow_nonneg (norm_nonneg z) _) (norm_nonneg a)
  exact hprod_le p.roots hz_min

/-- Any non-empty principal Zariski open set `V(I) \ V(h)` of an irreducible variety `V(I)` over
`ℂ` passing through `0` contains `0` in its Euclidean closure. -/
theorem mem_closure_principal_open {D : ℕ} (I : Ideal (MvPolynomial (Fin D) ℂ))
    [hI : I.IsPrime] (h0 : ∀ P ∈ I, MvPolynomial.eval 0 P = 0)
    {h : MvPolynomial (Fin D) ℂ} (hh : h ∉ I) :
    (0 : Fin D → ℂ) ∈ closure {p : Fin D → ℂ |
      (∀ P ∈ I, MvPolynomial.eval p P = 0) ∧ MvPolynomial.eval p h ≠ 0} := by
  let R := MvPolynomial (Fin D) ℂ
  let B := R ⧸ I
  have : IsDomain B := Ideal.Quotient.isDomain I
  have : Algebra.FiniteType ℂ R := inferInstance
  obtain ⟨d, _, f, hf_inj, hf_int⟩ :=
    exists_integral_inj_algHom_of_quotient I (Ideal.IsPrime.ne_top hI)
  let ev₀ : B →ₐ[ℂ] ℂ := Ideal.Quotient.liftₐ I (MvPolynomial.aeval 0) fun P hP => h0 P hP
  let c_shift : Fin d → ℂ := fun j => ev₀ (f (MvPolynomial.X j))
  let shiftEquiv : MvPolynomial (Fin d) ℂ ≃ₐ[ℂ] MvPolynomial (Fin d) ℂ :=
    AlgEquiv.ofAlgHom
      (MvPolynomial.aeval fun j => MvPolynomial.X j - MvPolynomial.C (c_shift j))
      (MvPolynomial.aeval fun j => MvPolynomial.X j + MvPolynomial.C (c_shift j))
      (by ext j; simp)
      (by ext j; simp)
  let π : MvPolynomial (Fin d) ℂ →ₐ[ℂ] B := f.comp shiftEquiv.toAlgHom
  have hπ_inj : Function.Injective π := hf_inj.comp shiftEquiv.injective
  have hπ_int : π.IsIntegral :=
    (RingHom.isIntegral_of_surjective _ shiftEquiv.surjective).trans _ _ hf_int
  have hπ_ev0 : ∀ j : Fin d, ev₀ (π (MvPolynomial.X j)) = 0 := by
    intro j
    have h1 : π (MvPolynomial.X j) = f (MvPolynomial.X j - MvPolynomial.C (c_shift j)) := by
      dsimp only [π, shiftEquiv]
      rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.ofAlgHom_apply, MvPolynomial.aeval_X]
    rw [h1, map_sub, map_sub, ← MvPolynomial.algebraMap_eq, f.commutes, ev₀.commutes,
      Algebra.algebraMap_self, RingHom.id_apply]
    exact sub_self _
  let R_base := MvPolynomial (Fin d) ℂ
  let : Algebra R_base B := π.toRingHom.toAlgebra
  have : IsScalarTower ℂ R_base B := IsScalarTower.of_algebraMap_eq fun c => (π.commutes c).symm
  have : Algebra.IsIntegral R_base B := ⟨fun b => hπ_int b⟩
  have : FaithfulSMul R_base B := (faithfulSMul_iff_algebraMap_injective R_base B).mpr hπ_inj
  have : Module.IsTorsionFree R_base B := FaithfulSMul.to_isTorsionFree R_base B
  let xB : Fin D → B := fun i => Ideal.Quotient.mk I (MvPolynomial.X i)
  have hxB_int : ∀ i : Fin D, IsIntegral R_base (xB i) := fun i => hπ_int (xB i)
  choose F_i hF_monic hF_eq using hxB_int
  have hrep_y : ∀ j : Fin d, ∃ y : R, Ideal.Quotient.mk I y = π (MvPolynomial.X j) :=
    fun j => Ideal.Quotient.mk_surjective _
  choose y_rep hy_rep using hrep_y
  let fiber0 : Set (Fin D → ℂ) :=
    {p : Fin D → ℂ | (∀ P ∈ I, MvPolynomial.eval p P = 0) ∧
      ∀ j : Fin d, MvPolynomial.eval p (y_rep j) = 0}
  have hfiber_finite : fiber0.Finite := by
    let F0 : Fin D → Polynomial ℂ := fun i => (F_i i).map (MvPolynomial.eval 0)
    have hF0_ne : ∀ i : Fin D, F0 i ≠ 0 := fun i => (hF_monic i).map _ |>.ne_zero
    have hsub : fiber0 ⊆ Set.pi Set.univ fun i => {z : ℂ | (F0 i).eval z = 0} := by
      intro p ⟨hpI, hpy⟩ i _
      let ev_p : B →ₐ[ℂ] ℂ := Ideal.Quotient.liftₐ I (MvPolynomial.aeval p) hpI
      have hcomp_π : ev_p.toRingHom.comp π.toRingHom = (MvPolynomial.eval (0 : Fin d → ℂ) :
          R_base →+* ℂ) := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp [ev_p]
        · intro j
          simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
            RingHom.coe_coe, ← hy_rep j]
          rw [MvPolynomial.eval_X]
          change MvPolynomial.eval p (y_rep j) = 0
          exact hpy j
      have hF_eval := congrArg ev_p.toRingHom (hF_eq i)
      rw [map_zero, Polynomial.hom_eval₂, ← Polynomial.eval_map] at hF_eval
      change ((F_i i).map (ev_p.toRingHom.comp π.toRingHom)).eval (ev_p (xB i)) = 0 at hF_eval
      have hevx : ev_p (xB i) = p i := by
        change MvPolynomial.eval p (MvPolynomial.X i) = p i
        simp
      rw [hcomp_π, hevx] at hF_eval
      exact hF_eval
    refine Set.Finite.subset ?_ hsub
    exact Set.Finite.pi fun i => (Polynomial.finite_setOfPred_isRoot (hF0_ne i))
  have hex_alpha : ∃ α : Fin D → ℂ, ∀ p ∈ fiber0, p ≠ 0 → ∑ i : Fin D, α i * p i ≠ 0 := by
    let S_ne : Finset (Fin D → ℂ) :=
      (hfiber_finite.subset (Set.sdiff_subset (s := fiber0) (t :=
        ({0} : Set (Fin D → ℂ))))).toFinset
    let P_prod : MvPolynomial (Fin D) ℂ :=
      ∏ p ∈ S_ne, ∑ i : Fin D, MvPolynomial.C (p i) * MvPolynomial.X i
    have hP_ne : P_prod ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun p hp => ?_
      have hp_ne : p ≠ 0 := ((Set.Finite.mem_toFinset _).mp hp).2
      rcases Function.ne_iff.mp hp_ne with ⟨i₀, hi₀⟩
      intro h0
      have hc := congrArg (MvPolynomial.coeffAddMonoidHom (Finsupp.single i₀ 1)) h0
      simp only [map_zero, MvPolynomial.coeffAddMonoidHom_apply, MvPolynomial.coeff_sum,
        MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X] at hc
      rw [Finset.sum_eq_single i₀ (fun i _ hi => by simp [Finsupp.single_eq_single_iff, hi])
        (by simp)] at hc
      simp only [↓reduceIte, mul_one] at hc
      exact hi₀ hc
    have hnot : ∃ α : Fin D → ℂ, MvPolynomial.eval α P_prod ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hP_ne (MvPolynomial.funext fun α => by simp [hall α])
    rcases hnot with ⟨α, hα⟩
    refine ⟨α, fun p hp_mem hp_ne hsum => ?_⟩
    have hpS : p ∈ S_ne := (Set.Finite.mem_toFinset _).mpr ⟨hp_mem, hp_ne⟩
    have hmul0 : MvPolynomial.eval α P_prod = 0 := by
      simp only [P_prod, MvPolynomial.eval_prod, MvPolynomial.eval_sum, MvPolynomial.eval_mul,
        MvPolynomial.eval_C, MvPolynomial.eval_X]
      refine Finset.prod_eq_zero hpS ?_
      simpa only [mul_comm] using hsum
    exact hα hmul0
  rcases hex_alpha with ⟨α, hα_sep⟩
  let θ : B := ∑ i : Fin D, α i • xB i
  have hθ_int : IsIntegral R_base θ := by
    refine Finset.sum_induction (fun i => α i • xB i) (fun x => IsIntegral R_base x)
      (fun _ _ ha hb => ha.add hb) isIntegral_zero fun i _ => ?_
    have hsm : α i • xB i = algebraMap R_base B (MvPolynomial.C (α i)) * xB i := by
      change α i • xB i = π (MvPolynomial.C (α i)) * xB i
      rw [← MvPolynomial.algebraMap_eq, π.commutes, Algebra.smul_def]
    rw [hsm]
    exact isIntegral_algebraMap.mul (Algebra.IsIntegral.isIntegral (R := R_base) (xB i))
  have hθ_ev0 : ev₀ θ = 0 := by
    simp only [θ, map_sum, map_smul, smul_eq_mul]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hxB0 : ev₀ (xB i) = 0 := by
      change MvPolynomial.aeval (0 : Fin D → ℂ) (MvPolynomial.X i) = 0
      simp
    rw [hxB0, mul_zero]
  let : UniqueFactorizationMonoid R_base := MvPolynomial.uniqueFactorizationMonoid (Fin d)
  let G : Polynomial R_base := minpoly R_base θ
  have hG_monic : G.Monic := minpoly.monic hθ_int
  have hG_deg : 0 < G.natDegree := minpoly.natDegree_pos hθ_int
  have hG_aeval : Polynomial.aeval θ G = 0 := minpoly.aeval R_base θ
  have hG_coeff0_zero : MvPolynomial.eval 0 (G.coeff 0) = 0 := by
    have hev := congrArg ev₀ hG_aeval
    rw [map_zero, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, map_sum] at hev
    rw [Finset.sum_eq_single 0 (fun k _ hk => by
        rw [map_mul, map_pow, hθ_ev0, zero_pow hk, mul_zero])
      (by simp)] at hev
    rw [pow_zero, mul_one] at hev
    have hev_π : ev₀ (algebraMap R_base B (G.coeff 0)) = MvPolynomial.eval 0 (G.coeff 0) := by
      change ev₀ (π (G.coeff 0)) = MvPolynomial.eval 0 (G.coeff 0)
      have hcomp : ev₀.comp π = MvPolynomial.aeval 0 := by
        ext j
        simp only [AlgHom.coe_comp, Function.comp_apply, MvPolynomial.aeval_X]
        exact hπ_ev0 j
      exact congrFun (congrArg DFunLike.coe hcomp) (G.coeff 0)
    rw [hev_π] at hev
    exact hev
  let h_bar : B := Ideal.Quotient.mk I h
  have hh_bar_ne : h_bar ≠ 0 := fun h0 => hh (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  have hh_bar_int : IsIntegral R_base h_bar := hπ_int h_bar
  have hc₀_ne : (minpoly R_base h_bar).coeff 0 ≠ 0 := by
    intro hc0
    have hdvd : Polynomial.X ∣ minpoly R_base h_bar := Polynomial.X_dvd_iff.mpr hc0
    rcases hdvd with ⟨Q, hQ⟩
    have hQ_ne : Q ≠ 0 := by
      intro hQ0; rw [hQ0, mul_zero] at hQ; exact minpoly.ne_zero hh_bar_int hQ
    have hQ_ev : Polynomial.aeval h_bar Q = 0 := by
      have hev := minpoly.aeval R_base h_bar
      rw [hQ, map_mul, Polynomial.aeval_X] at hev
      exact (mul_eq_zero.mp hev).resolve_left hh_bar_ne
    have hdeg_lt : Q.degree < (minpoly R_base h_bar).degree := by
      rw [hQ, Polynomial.degree_mul, Polynomial.degree_X, Polynomial.degree_eq_natDegree hQ_ne]
      exact_mod_cast Nat.lt_add_of_pos_left one_pos
    exact absurd hdeg_lt
      (not_lt.mpr (minpoly.IsIntegrallyClosed.degree_le_of_ne_zero hQ_ne hQ_ev))
  let c₀ : R_base := (minpoly R_base h_bar).coeff 0
  have hex_v : ∃ v : Fin d → ℂ, MvPolynomial.eval v c₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hc₀_ne (MvPolynomial.funext fun v => hall v)
  rcases hex_v with ⟨v, hv⟩
  let u_poly : Polynomial ℂ :=
    MvPolynomial.aeval (fun j => Polynomial.C (v j) * Polynomial.X) c₀
  have hu_ne : u_poly ≠ 0 := by
    intro hu0
    have h1 := congrArg (Polynomial.eval 1) hu0
    simp only [u_poly, Polynomial.eval_zero] at h1
    have hcomp : (Polynomial.aeval (R := ℂ) (1 : ℂ)).comp
        (MvPolynomial.aeval (fun j => Polynomial.C (v j) * Polynomial.X)) =
          MvPolynomial.aeval v := by
      ext j; simp
    have h2 : Polynomial.eval 1 u_poly = MvPolynomial.eval v c₀ := by
      dsimp only [u_poly]
      rw [← Polynomial.coe_aeval_eq_eval, ← AlgHom.comp_apply, hcomp]
      rfl
    rw [h2] at h1
    exact hv h1
  let r_roots : Finset ℂ := u_poly.roots.toFinset
  have hδ : ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → r < δ → u_poly.eval (r : ℂ) ≠ 0 := by
    by_cases hr : (r_roots.filter (fun z : ℂ => z ≠ 0)).Nonempty
    · let S_pos := (r_roots.filter (fun z : ℂ => z ≠ 0)).image norm
      have hS_ne : S_pos.Nonempty := hr.image norm
      refine ⟨S_pos.min' hS_ne, ?_, fun r hr_pos hr_lt hev => ?_⟩
      · rw [Finset.lt_min'_iff]
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨z, hz, rfl⟩
        exact norm_pos_iff.mpr (Finset.mem_filter.mp hz).2
      · have hmem : (r : ℂ) ∈ r_roots.filter (fun z : ℂ => z ≠ 0) :=
          Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr
            ((Polynomial.mem_roots hu_ne).mpr hev), Complex.ofReal_ne_zero.mpr (ne_of_gt hr_pos)⟩
        have hle := Finset.min'_le S_pos ‖(r : ℂ)‖ (Finset.mem_image_of_mem norm hmem)
        have hrn : ‖(r : ℂ)‖ = r := by
          rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr_pos)]
        linarith
    · refine ⟨1, zero_lt_one, fun r hr_pos _ hev => ?_⟩
      have hmem : (r : ℂ) ∈ r_roots.filter (fun z : ℂ => z ≠ 0) :=
        Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr
          ((Polynomial.mem_roots hu_ne).mpr hev), Complex.ofReal_ne_zero.mpr (ne_of_gt hr_pos)⟩
      exact hr ⟨(r : ℂ), hmem⟩
  rcases hδ with ⟨δ, hδ_pos, hδ_spec⟩
  let R_sub := Algebra.adjoin R_base ({θ} : Set B)
  have : Algebra.IsIntegral R_sub B :=
    ⟨fun x => IsIntegral.tower_top (R := R_base) (Algebra.IsIntegral.isIntegral (R := R_base) x)⟩
  have : Algebra.FiniteType ℂ B := inferInstance
  let θ_sub : R_sub := ⟨θ, Algebra.subset_adjoin rfl⟩
  let f_sub : Polynomial R_base →ₐ[ℂ] R_sub :=
    { toRingHom := (Polynomial.aeval θ_sub).toRingHom
      commutes' := fun c => by
        change Polynomial.aeval θ_sub (Polynomial.C (algebraMap ℂ R_base c)) =
          algebraMap ℂ R_sub c
        rw [Polynomial.aeval_C]
        exact (IsScalarTower.algebraMap_apply ℂ R_base R_sub c).symm }
  have hf_sub_surj : Function.Surjective f_sub := by
    rintro ⟨y, hy⟩
    have hy' : y ∈ (Polynomial.aeval θ : Polynomial R_base →ₐ[R_base] B).range := by
      rwa [← Algebra.adjoin_singleton_eq_range_aeval]
    rcases hy' with ⟨Q, rfl⟩
    refine ⟨Q, Subtype.ext ?_⟩
    change ((Subalgebra.val R_sub).comp
      (Polynomial.aeval θ_sub : Polynomial R_base →ₐ[R_base] R_sub)) Q = Polynomial.aeval θ Q
    have hcomp : ((Subalgebra.val R_sub).comp
        (Polynomial.aeval θ_sub : Polynomial R_base →ₐ[R_base] R_sub)) = Polynomial.aeval θ := by
      apply Polynomial.algHom_ext
      simp [AlgHom.comp_apply, Polynomial.aeval_X, θ_sub]
    exact congrFun (congrArg DFunLike.coe hcomp) Q
  let eqv_sub : (Polynomial R_base ⧸ RingHom.ker f_sub.toRingHom) ≃ₐ[ℂ] R_sub :=
    Ideal.quotientKerAlgEquivOfSurjective hf_sub_surj
  have hstep : ∀ n : ℕ, ∃ (ev_n : B →ₐ[ℂ] ℂ),
      (∀ j : Fin d, ev_n (π (MvPolynomial.X j)) =
        ((min δ 1 / (2 * (n + 1 : ℝ)) : ℝ) : ℂ) * v j) ∧
      ‖ev_n θ‖ ^ G.natDegree ≤
        ‖MvPolynomial.eval (fun j => ((min δ 1 / (2 * (n + 1 : ℝ)) : ℝ) : ℂ) * v j)
          (G.coeff 0)‖ ∧
      ev_n h_bar ≠ 0 := by
    intro n
    let r_n : ℝ := min δ 1 / (2 * (n + 1 : ℝ))
    have hr_pos : 0 < r_n := by positivity
    have hr_lt_δ : r_n < δ := by
      have hmin : min δ 1 ≤ δ := min_le_left _ _
      have hden : (1 : ℝ) < 2 * (n + 1 : ℝ) := by
        have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
      exact (div_lt_self (lt_min hδ_pos zero_lt_one) hden).trans_le hmin
    let t_n : Fin d → ℂ := fun j => (r_n : ℂ) * v j
    let G_n : Polynomial ℂ := G.map (MvPolynomial.eval t_n)
    have hG_n_monic : G_n.Monic := hG_monic.map _
    have hG_n_deg : 0 < G_n.natDegree := by
      rw [hG_monic.natDegree_map]; exact hG_deg
    obtain ⟨z_n, hz_root, hz_norm⟩ := exists_root_norm_pow_le_of_monic G_n hG_n_monic hG_n_deg
    let ψ_n : Polynomial R_base →ₐ[ℂ] ℂ :=
      { toRingHom :=
          (Polynomial.evalRingHom z_n).comp (Polynomial.mapRingHom (MvPolynomial.eval t_n))
        commutes' := fun c => by
          change Polynomial.eval z_n
            ((Polynomial.C (algebraMap ℂ R_base c)).map (MvPolynomial.eval t_n)) = c
          rw [Polynomial.map_C, Polynomial.eval_C, MvPolynomial.algebraMap_eq,
            MvPolynomial.eval_C] }
    have hker_le : RingHom.ker f_sub.toRingHom ≤ RingHom.ker ψ_n.toRingHom := by
      intro Q hQ
      rw [RingHom.mem_ker] at hQ ⊢
      have hQ_ev : Polynomial.aeval θ Q = 0 := by
        have hval := congrArg (Subalgebra.val R_sub) hQ
        change (Subalgebra.val R_sub) (Polynomial.aeval θ_sub Q) = (Subalgebra.val R_sub) 0 at hval
        rwa [← Polynomial.aeval_algHom_apply, map_zero] at hval
      have hdvd : G ∣ Q := minpoly.isIntegrallyClosed_dvd hθ_int hQ_ev
      rcases hdvd with ⟨Q', rfl⟩
      rw [map_mul]
      change ((G.map (MvPolynomial.eval t_n)).eval z_n) *
        ((Q'.map (MvPolynomial.eval t_n)).eval z_n) = 0
      rw [hz_root, zero_mul]
    let ψ_quot : (Polynomial R_base ⧸ RingHom.ker f_sub.toRingHom) →ₐ[ℂ] ℂ :=
      Ideal.Quotient.liftₐ _ ψ_n hker_le
    let ψ_sub : R_sub →ₐ[ℂ] ℂ := ψ_quot.comp eqv_sub.symm.toAlgHom
    have hψ_sub_surj : Function.Surjective ψ_sub := fun c =>
      ⟨algebraMap ℂ R_sub c, by simp [ψ_sub.commutes c]⟩
    let m_sub : Ideal R_sub := RingHom.ker ψ_sub.toRingHom
    have hm_sub_max : m_sub.IsMaximal :=
      RingHom.ker_isMaximal_of_surjective ψ_sub.toRingHom hψ_sub_surj
    obtain ⟨P_B, _, hP_under⟩ :=
      Ideal.exists_ideal_over_maximal_of_isIntegral (R := R_sub) (S := B) m_sub (by
        rw [(RingHom.injective_iff_ker_eq_bot _).mp Subtype.val_injective]
        exact bot_le)
    obtain ⟨ev_n, hev_ker⟩ := algHom_of_isMaximal_of_finiteType P_B
    have hev_on_sub : ∀ x : R_sub, ev_n (x : B) = ψ_sub x := by
      intro x
      have hmem_m : x - algebraMap ℂ R_sub (ψ_sub x) ∈ m_sub := by
        rw [RingHom.mem_ker]
        change ψ_sub (x - algebraMap ℂ R_sub (ψ_sub x)) = 0
        rw [map_sub, ψ_sub.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
      have hmem_P : (x : B) - algebraMap ℂ B (ψ_sub x) ∈ P_B := by
        have h1 : x - algebraMap ℂ R_sub (ψ_sub x) ∈ P_B.under R_sub := hP_under ▸ hmem_m
        exact h1
      have h0 : ev_n ((x : B) - algebraMap ℂ B (ψ_sub x)) = 0 := by
        change ((x : B) - algebraMap ℂ B (ψ_sub x)) ∈ RingHom.ker ev_n.toRingHom
        rw [hev_ker]
        exact hmem_P
      rw [map_sub, ev_n.commutes, sub_eq_zero] at h0
      exact h0
    have hev_t : ∀ j : Fin d, ev_n (π (MvPolynomial.X j)) = t_n j := by
      intro j
      let xj : R_sub := algebraMap R_base R_sub (MvPolynomial.X j)
      have hxj_coe : (xj : B) = π (MvPolynomial.X j) := rfl
      rw [← hxj_coe, hev_on_sub xj]
      have hfq : f_sub (Polynomial.C (MvPolynomial.X j)) = xj := by
        ext1
        simp [f_sub, θ_sub, xj]
      rw [← hfq]
      change ψ_quot (eqv_sub.symm (f_sub (Polynomial.C (MvPolynomial.X j)))) = t_n j
      have heqv : eqv_sub.symm (f_sub (Polynomial.C (MvPolynomial.X j))) =
          Ideal.Quotient.mk (RingHom.ker f_sub.toRingHom) (Polynomial.C (MvPolynomial.X j)) := by
        apply eqv_sub.injective
        rw [eqv_sub.apply_symm_apply]
        rfl
      rw [heqv]
      change ψ_n (Polynomial.C (MvPolynomial.X j)) = t_n j
      dsimp [ψ_n]
      rw [Polynomial.map_C, Polynomial.eval_C, MvPolynomial.eval_X]
    have hev_θ : ev_n θ = z_n := by
      have hθ_coe : (θ_sub : B) = θ := rfl
      rw [← hθ_coe, hev_on_sub θ_sub]
      have hfX : f_sub Polynomial.X = θ_sub := by
        ext1; simp [f_sub, θ_sub]
      rw [← hfX]
      change ψ_quot (eqv_sub.symm (f_sub Polynomial.X)) = z_n
      have heqv : eqv_sub.symm (f_sub Polynomial.X) =
          Ideal.Quotient.mk (RingHom.ker f_sub.toRingHom) Polynomial.X := by
        apply eqv_sub.injective
        rw [eqv_sub.apply_symm_apply]
        rfl
      rw [heqv]
      change ψ_n Polynomial.X = z_n
      simp [ψ_n]
    refine ⟨ev_n, hev_t, ?_, ?_⟩
    · rw [hev_θ, ← hG_monic.natDegree_map (MvPolynomial.eval t_n)]
      dsimp only [G_n, t_n, r_n] at hz_norm
      rw [Polynomial.coeff_map] at hz_norm
      exact hz_norm
    · intro hh0
      have hc0_eval : MvPolynomial.eval t_n c₀ = 0 := by
        have hcomp : ev_n.toRingHom.comp π.toRingHom = (MvPolynomial.eval t_n : R_base →+* ℂ) := by
          apply MvPolynomial.ringHom_ext
          · intro c; simp
          · intro j; simp [hev_t j]
        have haev := congrArg ev_n (minpoly.aeval R_base h_bar)
        rw [map_zero, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, map_sum] at haev
        rw [Finset.sum_eq_single 0 (fun k _ hk => by rw [map_mul, map_pow, hh0, zero_pow hk,
          mul_zero])
          (by simp)] at haev
        rw [pow_zero, mul_one] at haev
        change (ev_n.toRingHom.comp π.toRingHom) c₀ = 0 at haev
        rw [hcomp] at haev
        exact haev
      have hu_eval : u_poly.eval (r_n : ℂ) = MvPolynomial.eval t_n c₀ := by
        have hcomp : (Polynomial.aeval (R := ℂ) (r_n : ℂ)).comp
            (MvPolynomial.aeval (fun j => Polynomial.C (v j) * Polynomial.X)) =
            MvPolynomial.aeval t_n := by
          ext j
          simp only [AlgHom.coe_comp, Function.comp_apply, MvPolynomial.aeval_X, map_mul,
            Polynomial.aeval_C, Polynomial.aeval_X, Algebra.algebraMap_self, RingHom.id_apply]
          dsimp [t_n]
          ring
        rw [← Polynomial.coe_aeval_eq_eval, ← MvPolynomial.coe_aeval_eq_eval]
        exact congrFun (congrArg DFunLike.coe hcomp) c₀
      rw [hc0_eval] at hu_eval
      exact hδ_spec r_n hr_pos hr_lt_δ hu_eval
  choose ev_seq hev_t hev_norm hev_h using hstep
  let p_seq : ℕ → Fin D → ℂ := fun n i => ev_seq n (xB i)
  have hp_in_V : ∀ n : ℕ, (∀ P ∈ I, MvPolynomial.eval (p_seq n) P = 0) ∧
      MvPolynomial.eval (p_seq n) h ≠ 0 := by
    intro n
    have hcomp : MvPolynomial.aeval (p_seq n) = (ev_seq n).comp (Ideal.Quotient.mkₐ ℂ I) := by
      ext i
      simp only [AlgHom.coe_comp, Function.comp_apply, MvPolynomial.aeval_X]
      rfl
    refine ⟨fun P hP => ?_, ?_⟩
    · have h1 := congrFun (congrArg DFunLike.coe hcomp) P
      change MvPolynomial.eval (p_seq n) P = ev_seq n (Ideal.Quotient.mk I P) at h1
      rw [h1, Ideal.Quotient.eq_zero_iff_mem.mpr hP, map_zero]
    · have h1 := congrFun (congrArg DFunLike.coe hcomp) h
      change MvPolynomial.eval (p_seq n) h = ev_seq n (Ideal.Quotient.mk I h) at h1
      rw [h1]
      exact hev_h n
  let M_i : Fin D → ℝ := fun i =>
    1 + ∑ k ∈ Finset.range (F_i i).natDegree,
      ∑ α ∈ ((F_i i).coeff k).support, ‖((F_i i).coeff k).coeff α‖ *
        ∏ j : Fin d, max 1 ‖v j‖ ^ α j
  have hp_bound : ∀ n : ℕ, ∀ i : Fin D, ‖p_seq n i‖ ≤ M_i i := by
    intro n i
    let r_n : ℝ := min δ 1 / (2 * (n + 1 : ℝ))
    let t_n : Fin d → ℂ := fun j => (r_n : ℂ) * v j
    have hr_le : r_n ≤ 1 := by
      have hmin : min δ 1 ≤ 1 := min_le_right _ _
      have hden : (1 : ℝ) ≤ 2 * (n + 1 : ℝ) := by
        have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
      exact (div_le_self (le_of_lt (lt_min hδ_pos zero_lt_one)) hden).trans hmin
    have ht_bound : ∀ j : Fin d, ‖t_n j‖ ≤ max 1 ‖v j‖ := by
      intro j
      calc
        ‖t_n j‖ = r_n * ‖v j‖ := by
          simp [t_n, Complex.norm_real, Real.norm_of_nonneg (show 0 ≤ r_n by positivity)]
        _ ≤ 1 * ‖v j‖ := mul_le_mul_of_nonneg_right hr_le (norm_nonneg _)
        _ = ‖v j‖ := one_mul _
        _ ≤ max 1 ‖v j‖ := le_max_right _ _
    have hcomp : (ev_seq n).toRingHom.comp π.toRingHom =
      (MvPolynomial.eval t_n : R_base →+* ℂ) := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp
      · intro j
        change ev_seq n (π (MvPolynomial.X j)) = MvPolynomial.eval t_n (MvPolynomial.X j)
        rw [MvPolynomial.eval_X]
        dsimp only [t_n, r_n]
        exact hev_t n j
    let Fi_n : Polynomial ℂ := (F_i i).map (MvPolynomial.eval t_n)
    have hFi_monic : Fi_n.Monic := (hF_monic i).map _
    have hFi_eval : Fi_n.eval (p_seq n i) = 0 := by
      have h1 := congrArg (ev_seq n).toRingHom (hF_eq i)
      rw [map_zero, Polynomial.hom_eval₂, ← Polynomial.eval_map] at h1
      change ((F_i i).map ((ev_seq n).toRingHom.comp π.toRingHom)).eval (p_seq n i) = 0 at h1
      rwa [hcomp] at h1
    have hrb := root_bound_of_monic_eval_eq_zero Fi_n hFi_monic hFi_eval
    rw [(hF_monic i).natDegree_map] at hrb
    refine hrb.trans (add_le_add_right (Finset.sum_le_sum fun k _ => ?_) 1)
    rw [Polynomial.coeff_map, MvPolynomial.eval_eq]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ => ?_)
    rw [norm_mul, norm_prod]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine le_trans (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => ?_)
      (Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.subset_univ _)
        (fun _ _ => by positivity) fun j _ _ => one_le_pow₀ (le_max_left _ _))
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (ht_bound j) _
  let K_box : Set (Fin D → ℂ) := Set.pi Set.univ fun i => Metric.closedBall (0 : ℂ) (M_i i)
  have hK_compact : IsCompact K_box :=
    isCompact_univ_pi fun i => isCompact_closedBall 0 (M_i i)
  have hp_mem_K : ∀ n : ℕ, p_seq n ∈ K_box := fun n i _ => by
    simpa [Metric.mem_closedBall, dist_zero_right] using hp_bound n i
  obtain ⟨p_lim, hp_lim_mem, φ, hφ_mono, hφ_lim⟩ := hK_compact.tendsto_subseq hp_mem_K
  have hp_lim_fiber : p_lim ∈ fiber0 := by
    refine ⟨fun P hP => ?_, fun j => ?_⟩
    · have hcont : Continuous fun p : Fin D → ℂ => MvPolynomial.eval p P :=
        MvPolynomial.continuous_eval P
      have htend : Tendsto (fun n => MvPolynomial.eval (p_seq (φ n)) P) atTop
          (𝓝 (MvPolynomial.eval p_lim P)) :=
        (hcont.tendsto p_lim).comp hφ_lim
      have hzero : (fun n => MvPolynomial.eval (p_seq (φ n)) P) = fun _ => 0 := by
        ext n; exact (hp_in_V (φ n)).1 P hP
      rw [hzero] at htend
      exact (tendsto_const_nhds_iff.mp htend).symm
    · have hcont : Continuous fun p : Fin D → ℂ => MvPolynomial.eval p (y_rep j) :=
        MvPolynomial.continuous_eval (y_rep j)
      have htend1 : Tendsto (fun n => MvPolynomial.eval (p_seq (φ n)) (y_rep j)) atTop
          (𝓝 (MvPolynomial.eval p_lim (y_rep j))) :=
        (hcont.tendsto p_lim).comp hφ_lim
      have hval : ∀ n : ℕ, MvPolynomial.eval (p_seq (φ n)) (y_rep j) =
          ((min δ 1 / (2 * (φ n + 1 : ℝ)) : ℝ) : ℂ) * v j := by
        intro n
        have hcomp : MvPolynomial.aeval (p_seq (φ n)) =
            (ev_seq (φ n)).comp (Ideal.Quotient.mkₐ ℂ I) := by
          ext i
          simp only [AlgHom.coe_comp, Function.comp_apply, MvPolynomial.aeval_X]
          rfl
        have h1 := congrFun (congrArg DFunLike.coe hcomp) (y_rep j)
        change MvPolynomial.eval (p_seq (φ n)) (y_rep j) =
          ev_seq (φ n) (Ideal.Quotient.mk I (y_rep j)) at h1
        rw [h1, hy_rep j]
        exact hev_t (φ n) j
      have hr_tend : Tendsto (fun n : ℕ => ((min δ 1 / (2 * (φ n + 1 : ℝ)) : ℝ) : ℂ) * v j)
          atTop (𝓝 0) := by
        have h_nat : Tendsto (fun n : ℕ => (φ n : ℝ)) atTop atTop :=
          tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop
        have h_real : Tendsto (fun n : ℕ => min δ 1 / (2 * (φ n + 1 : ℝ))) atTop (𝓝 0) := by
          refine tendsto_const_nhds.div_atTop ?_
          exact Tendsto.const_mul_atTop zero_lt_two (h_nat.atTop_add tendsto_const_nhds)
        simpa using (Complex.continuous_ofReal.tendsto 0 |>.comp h_real).mul_const (v j)
      simp_rw [hval] at htend1
      exact tendsto_nhds_unique htend1 hr_tend
  have hp_lim_sep : ∑ i : Fin D, α i * p_lim i = 0 := by
    have hcont : Continuous fun p : Fin D → ℂ => ∑ i : Fin D, α i * p i := by fun_prop
    have htend1 : Tendsto (fun n => ∑ i : Fin D, α i * p_seq (φ n) i) atTop
        (𝓝 (∑ i : Fin D, α i * p_lim i)) :=
      (hcont.tendsto p_lim).comp hφ_lim
    have ht_tend : Tendsto (fun n : ℕ => fun j : Fin d =>
        ((min δ 1 / (2 * (φ n + 1 : ℝ)) : ℝ) : ℂ) * v j) atTop (𝓝 0) := by
      rw [tendsto_pi_nhds]
      intro j
      have h_nat : Tendsto (fun n : ℕ => (φ n : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop
      have h_real : Tendsto (fun n : ℕ => min δ 1 / (2 * (φ n + 1 : ℝ))) atTop (𝓝 0) := by
        refine tendsto_const_nhds.div_atTop ?_
        exact Tendsto.const_mul_atTop zero_lt_two (h_nat.atTop_add tendsto_const_nhds)
      simpa using (Complex.continuous_ofReal.tendsto 0 |>.comp h_real).mul_const (v j)
    have hG0_tend : Tendsto (fun n : ℕ =>
        ‖MvPolynomial.eval (fun j => ((min δ 1 / (2 * (φ n + 1 : ℝ)) : ℝ) : ℂ) * v j)
          (G.coeff 0)‖) atTop (𝓝 0) := by
      have hc := ((MvPolynomial.continuous_eval (G.coeff 0)).norm.tendsto 0).comp ht_tend
      rw [hG_coeff0_zero, norm_zero] at hc
      exact hc
    have hpow_tend : Tendsto (fun n : ℕ => ‖ev_seq (φ n) θ‖ ^ G.natDegree) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hG0_tend ?_ ?_
      · intro n; positivity
      · intro n; exact hev_norm (φ n)
    have hnorm_tend : Tendsto (fun n : ℕ => ‖ev_seq (φ n) θ‖) atTop (𝓝 0) := by
      have hroot : Tendsto (fun x : ℝ => x ^ (G.natDegree : ℝ)⁻¹) (𝓝 0) (𝓝 0) := by
        have hne : (G.natDegree : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (ne_of_gt hG_deg))
        have h_lim := (Real.continuous_rpow_const (q := (G.natDegree : ℝ)⁻¹)
          (by positivity)).tendsto 0
        rwa [Real.zero_rpow hne] at h_lim
      have hcomp := hroot.comp hpow_tend
      refine hcomp.congr fun n => ?_
      have hpos : (G.natDegree : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hG_deg)
      dsimp only [Function.comp_apply]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), mul_inv_cancel₀ hpos,
        Real.rpow_one]
    have hθ_tend : Tendsto (fun n : ℕ => ev_seq (φ n) θ) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_tend
    have hev_eq : ∀ n : ℕ, ∑ i : Fin D, α i * p_seq (φ n) i = ev_seq (φ n) θ := by
      intro n
      simp [θ, p_seq, map_sum, map_smul, smul_eq_mul]
    simp_rw [hev_eq] at htend1
    exact tendsto_nhds_unique htend1 hθ_tend
  have hp_lim_zero : p_lim = 0 := by
    by_contra hne
    exact hα_sep p_lim hp_lim_fiber hne hp_lim_sep
  rw [hp_lim_zero] at hφ_lim
  exact mem_closure_iff_seq_limit.mpr ⟨fun n => p_seq (φ n), fun n => hp_in_V (φ n), hφ_lim⟩

end Papers.arxiv_2503_22633
