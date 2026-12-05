module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziad Ghanem, "A Symmetric-Key Cryptosystem
   Based on the Burnside Ring of a Compact Lie Group", arXiv:2510.10901 (v1),
   https://arxiv.org/abs/2510.10901. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2510_10901/README.md.
-/

public import PaperLib.Analysis.BrouwerDegree.Basic
public import PaperLib.Dynamics.FixedPoints.RegularApproximation
public import PaperLib.Dynamics.FixedPoints.RegularEquivariant
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Order.Interval.Set.Infinite

/-! # $\mathbb{Z}/2\mathbb{Z}$-Equivariant Brouwer Degree Parity and Antipodal Degree -/
@[expose] public section
namespace Papers.arxiv_2510_10901
open Filter Metric Set Topology
open scoped RealInnerProductSpace

/-- The Brouwer degree of `x ↦ -x` on `Metric.ball 0 1` at `0` equals `(-1 : ℤ) ^ finrank ℝ E`. -/
theorem brouwerDegree_neg_unit_ball_eq_neg_one_pow_finrank {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] : TauCeti.brouwerDegree (fun x : E ↦ -x)
    (Metric.ball 0 1) 0 = (-1 : ℤ) ^ Module.finrank ℝ E := by
  by_cases hd : Module.finrank ℝ E = 0
  · have := Module.finrank_zero_iff.mp hd
    rw [show (fun x : E ↦ -x) = id from funext fun x ↦ Subsingleton.elim (-x) x,
      TauCeti.brouwerDegree_id_of_mem Metric.isOpen_ball (Metric.mem_ball_self zero_lt_one), hd,
      pow_zero]
  · let f' : E →L[ℝ] E := -ContinuousLinearMap.id ℝ E
    have hdet : f'.det = (-1 : ℝ) ^ Module.finrank ℝ E := by rw [ContinuousLinearMap.det,
      show f'.toLinearMap = (-1 : ℝ) • LinearMap.id from LinearMap.ext fun x ↦ by simp [f'],
      LinearMap.det_smul, LinearMap.det_id, mul_one]
    rw [TauCeti.brouwerDegree_eq_sign_det_of_unique Metric.isOpen_ball Metric.isBounded_ball
      continuous_neg.continuousOn (Metric.mem_ball_self zero_lt_one) neg_zero
      (fun _ _ hx ↦ neg_eq_zero.mp hx) (hasFDerivAt_id (0 : E)).neg
      (by rw [hdet]; exact pow_ne_zero _ (by norm_num)), hdet]
    induction Module.finrank ℝ E with | zero => simp | succ n ih =>
      rw [pow_succ, pow_succ, sign_mul, SignType.coe_mul, ih]; norm_num

private lemma eq_zero_of_neg_eq' {V : Type*} [AddCommGroup V] [Module ℝ V] {v : V} (h : -v = v) :
    v = 0 := (smul_eq_zero.mp (show (2 : ℝ) • v = 0 by
  rw [two_smul]; nth_rw 1 [← h]; exact neg_add_cancel v)).resolve_left (by norm_num)
private lemma dvd_two_sum_of_involution {α : Type*} (τ : α → α) (σ : α → ℤ) (S : Finset α)
    (hmem : ∀ x ∈ S, τ x ∈ S) (hinv : ∀ x ∈ S, τ (τ x) = x)
    (hne : ∀ x ∈ S, τ x ≠ x) (hσ : ∀ x ∈ S, σ (τ x) = σ x) :
    (2 : ℤ) ∣ ∑ x ∈ S, σ x := by classical
  induction hn : S.card using Nat.strong_induction_on generalizing S with | ind n ih =>
  rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  · let S₁ := S.erase x₀; let S₂ := S₁.erase (τ x₀)
    have hx₀₁ : τ x₀ ∈ S₁ := Finset.mem_erase.mpr ⟨hne x₀ hx₀, hmem x₀ hx₀⟩
    have hsub : S₂ ⊆ S := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
    have h1 : S₁.card + 1 = S.card := Finset.card_erase_add_one hx₀
    have h2 : S₂.card + 1 = S₁.card := Finset.card_erase_add_one hx₀₁
    have hdvd := ih S₂.card (by omega) S₂ (fun x hx ↦ Finset.mem_erase.mpr
      ⟨fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1 (by
        nth_rw 1 [← hinv x (hsub hx)]; rw [h, hinv x₀ hx₀]),
       Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hx).1 (by
        nth_rw 1 [← hinv x (hsub hx)]; rw [h]), hmem x (hsub hx)⟩⟩)
      (fun x hx ↦ hinv x (hsub hx)) (fun x hx ↦ hne x (hsub hx))
      (fun x hx ↦ hσ x (hsub hx)) rfl
    rw [← Finset.add_sum_erase S σ hx₀, ← Finset.add_sum_erase S₁ σ hx₀₁, ← add_assoc, hσ x₀ hx₀,
      ← two_mul]; exact dvd_add (dvd_mul_right 2 (σ x₀)) hdvd
private lemma exists_pos_le_norm_frontier {F : Type*} [NormedAddCommGroup F] [ProperSpace F]
    {W : Set F} (hW : Bornology.IsBounded W) {f : F → F} (hf : ContinuousOn f (closure W))
    (hfr : (0 : F) ∉ f '' frontier W) : ∃ m > 0, ∀ z ∈ frontier W, m ≤ ‖f z‖ := by
  rcases (frontier W).eq_empty_or_nonempty with hemp | hne
  · exact ⟨1, zero_lt_one, fun z hz ↦ by simp [hemp] at hz⟩
  · obtain ⟨z₀, hz₀, hmin⟩ := (isCompact_of_isClosed_isBounded isClosed_frontier
      (hW.closure.subset frontier_subset_closure)).exists_isMinOn hne
      (hf.mono frontier_subset_closure).norm
    exact ⟨‖f z₀‖, norm_pos_iff.mpr fun h0 ↦ hfr ⟨z₀, hz₀, h0⟩, fun z hz ↦ hmin hz⟩
private lemma sign_det_sub_sign_det_dvd_two (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    (2 : ℤ) ∣ ((SignType.sign a : ℤ) - (SignType.sign b : ℤ)) := by
  rcases lt_trichotomy a 0 with _ | rfl | _ <;> rcases lt_trichotomy b 0 with _ | rfl | _ <;>
    simp_all [sign_neg, sign_pos]

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev EProd (m n : ℕ) := EuclideanSpace ℝ (Fin m ⊕ Fin n)
private noncomputable def mkCLM {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f : X → Y) (ha : ∀ x y,
    f (x + y) = f x + f y) (hs : ∀ (c : ℝ) x, f (c • x) = c • f x) : X →L[ℝ] Y :=
  ({ toFun := f, map_add' := ha, map_smul' := hs } : X →ₗ[ℝ] Y).toContinuousLinearMap
private noncomputable def eucLE (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] : V ≃ₗ[ℝ] Euc (Module.finrank ℝ V) :=
  (Module.finBasis ℝ V).equivFun.trans (EuclideanSpace.equiv _ ℝ).symm.toLinearEquiv
private noncomputable def fst (m n : ℕ) : EProd m n →L[ℝ] Euc m := mkCLM (fun z ↦ WithLp.toLp 2
  (fun i ↦ z (Sum.inl i))) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
private noncomputable def snd (m n : ℕ) : EProd m n →L[ℝ] Euc n := mkCLM (fun z ↦ WithLp.toLp 2
  (fun j ↦ z (Sum.inr j))) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
private noncomputable def inl (m n : ℕ) : Euc m →L[ℝ] EProd m n := mkCLM
  (fun a ↦ WithLp.toLp 2 (Sum.elim a 0)) (fun _ _ ↦ PiLp.ext fun x ↦ by rcases x <;> simp)
  (fun _ _ ↦ PiLp.ext fun x ↦ by rcases x <;> simp)
private noncomputable def inr (m n : ℕ) : Euc n →L[ℝ] EProd m n := mkCLM
  (fun b ↦ WithLp.toLp 2 (Sum.elim 0 b)) (fun _ _ ↦ PiLp.ext fun x ↦ by rcases x <;> simp)
  (fun _ _ ↦ PiLp.ext fun x ↦ by rcases x <;> simp)
private noncomputable def flipS (m n : ℕ) : EProd m n →L[ℝ] EProd m n :=
  (inl m n).comp (fst m n) - (inr m n).comp (snd m n)

section
variable {m n : ℕ}
@[simp] private lemma fst_inl (a : Euc m) : fst m n (inl m n a) = a := PiLp.ext fun _ ↦ rfl
@[simp] private lemma fst_inr (b : Euc n) : fst m n (inr m n b) = 0 := PiLp.ext fun _ ↦ rfl
@[simp] private lemma snd_inl (a : Euc m) : snd m n (inl m n a) = 0 := PiLp.ext fun _ ↦ rfl
@[simp] private lemma snd_inr (b : Euc n) : snd m n (inr m n b) = b := PiLp.ext fun _ ↦ rfl
@[simp] private lemma fst_flip (z) : fst m n (flipS m n z) = fst m n z := by simp [flipS]
@[simp] private lemma snd_flip (z) : snd m n (flipS m n z) = -snd m n z := by simp [flipS]
private lemma eProd_ext {x y : EProd m n} (h₁ : fst m n x = fst m n y)
    (h₂ : snd m n x = snd m n y) : x = y :=
  PiLp.ext fun s ↦ by rcases s with i | j <;> [exact congrArg (· i) h₁; exact congrArg (· j) h₂]
@[simp] private lemma flipS_inl (a) : flipS m n (inl m n a) = inl m n a :=
  eProd_ext (by simp) (by simp)
@[simp] private lemma flipS_inr (b) : flipS m n (inr m n b) = -inr m n b :=
  eProd_ext (by simp) (by simp)
private lemma eProd_norm_sq (z : EProd m n) : ‖z‖ ^ 2 = ‖fst m n z‖ ^ 2 + ‖snd m n z‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fintype.sum_sum_type]; rfl
private lemma flipS_flipS (z) : flipS m n (flipS m n z) = z := eProd_ext (by simp) (by simp)
private lemma norm_inl (a) : ‖inl m n a‖ = ‖a‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), eProd_norm_sq]; simp
private noncomputable def flipCLE (m n : ℕ) : EProd m n ≃L[ℝ] EProd m n :=
  LinearEquiv.toContinuousLinearEquiv { (flipS m n : EProd m n →ₗ[ℝ] EProd m n) with
    invFun := flipS m n, left_inv := flipS_flipS, right_inv := flipS_flipS }
private noncomputable def eProdCLE (m n : ℕ) : EProd m n ≃L[ℝ] Euc m × Euc n :=
  LinearEquiv.toContinuousLinearEquiv
    { ((fst m n).prod (snd m n) : EProd m n →ₗ[ℝ] Euc m × Euc n) with
      invFun := fun p ↦ inl m n p.1 + inr m n p.2, left_inv := fun z ↦ eProd_ext (by simp)
        (by simp), right_inv := fun ⟨a, b⟩ ↦ Prod.ext (by simp) (by simp) }
private lemma snd_eq_zero {f : EProd m n → EProd m n}
    (hf : ∀ z, f (flipS m n z) = flipS m n (f z)) (z₁ : Euc m) : snd m n (f (inl m n z₁)) = 0 :=
  eq_zero_of_neg_eq' (by simpa using (congrArg (snd m n) (hf (inl m n z₁))).symm)
private lemma inl_eq_zero {f : EProd m n → EProd m n}
    (hf : ∀ z, f (flipS m n z) = flipS m n (f z)) {z₁ : Euc m}
    (h1 : fst m n (f (inl m n z₁)) = 0) : f (inl m n z₁) = 0 :=
  eProd_ext (by simpa using h1) (by simpa using snd_eq_zero hf z₁)
private lemma isBounded_fixedSlice {U : Set (EProd m n)} (hU : Bornology.IsBounded U) :
    Bornology.IsBounded ({z₁ : Euc m | inl m n z₁ ∈ U}) := by
  rw [Metric.isBounded_iff] at hU ⊢; rcases hU with ⟨C, hC⟩
  exact ⟨C, fun x hx y hy ↦ by simpa [dist_eq_norm, ← map_sub, norm_inl] using hC hx hy⟩
private lemma inl_mem_closure {U : Set (EProd m n)} {z₁ : Euc m}
    (hz₁ : z₁ ∈ closure {w₁ : Euc m | inl m n w₁ ∈ U}) : inl m n z₁ ∈ closure U :=
  closure_mono (Set.image_subset_iff.mpr fun _ hw₁ ↦ hw₁)
    (image_closure_subset_closure_image (inl m n).continuous ⟨z₁, hz₁, rfl⟩)
private lemma inl_mem_frontier {U : Set (EProd m n)} (hU : IsOpen U) {z₁ : Euc m}
    (hz₁ : z₁ ∈ frontier {w₁ : Euc m | inl m n w₁ ∈ U}) : inl m n z₁ ∈ frontier U := by
  have hpre : IsOpen {w₁ : Euc m | inl m n w₁ ∈ U} := hU.preimage (inl m n).continuous
  rw [hpre.frontier_eq] at hz₁; rw [hU.frontier_eq]; exact ⟨inl_mem_closure hz₁.1, hz₁.2⟩

private lemma det_fderiv_flipS {h : EProd m n → EProd m n} (hh_diff : ∀ z, DifferentiableAt ℝ h z)
    (hh_eq : ∀ z, h (flipS m n z) = flipS m n (h z)) (z : EProd m n) :
    (fderiv ℝ h (flipS m n z)).det = (fderiv ℝ h z).det := by
  have hfd := ((funext hh_eq : h ∘ flipCLE m n = flipCLE m n ∘ h) ▸ ((hh_diff _).hasFDerivAt.comp
    z (flipCLE m n).hasFDerivAt)).unique ((flipCLE m n).hasFDerivAt.comp z (hh_diff z).hasFDerivAt)
  have hconj : (fderiv ℝ h (flipS m n z)).toLinearMap =
      (flipCLE m n).toLinearEquiv.toLinearMap ∘ₗ (fderiv ℝ h z).toLinearMap ∘ₗ
        (flipCLE m n).toLinearEquiv.symm.toLinearMap := LinearMap.ext fun w ↦ by
    change (fderiv ℝ h (flipCLE m n z)) w = _
    simpa using DFunLike.congr_fun hfd ((flipCLE m n).symm w)
  rw [ContinuousLinearMap.det, hconj, LinearMap.det_conj _ (flipCLE m n).toLinearEquiv,
    ContinuousLinearMap.det]
private lemma det_fderiv_inl_eq_mul (z₁ : Euc m) {f : EProd m n → EProd m n}
    (hf_diff : DifferentiableAt ℝ f (inl m n z₁))
    (hf_eq : ∀ z, f (flipS m n z) = flipS m n (f z)) :
    (fderiv ℝ f (inl m n z₁)).det = (fderiv ℝ (fun w₁ ↦ fst m n (f (inl m n w₁))) z₁).det *
      ((snd m n).toLinearMap ∘ₗ (fderiv ℝ f (inl m n z₁)).toLinearMap ∘ₗ
        (inr m n).toLinearMap).det := by
  let z := inl m n z₁; have hflip_z : flipS m n z = z := flipS_inl z₁
  have hcomm : (fderiv ℝ f z).comp (flipS m n) = (flipS m n).comp (fderiv ℝ f z) := by
    have h1 := (by rw [hflip_z]; exact hf_diff :
      DifferentiableAt ℝ f (flipS m n z)).hasFDerivAt.comp z (flipS m n).hasFDerivAt
    rw [hflip_z, (funext hf_eq : f ∘ flipS m n = flipS m n ∘ f)] at h1
    exact h1.unique ((flipS m n).hasFDerivAt.comp z hf_diff.hasFDerivAt)
  let e := eProdCLE m n; let f' := fderiv ℝ f z
  have hoff1 : ∀ w₂, fst m n (f' (inr m n w₂)) = 0 := fun w₂ ↦ eq_zero_of_neg_eq'
    (by simpa using congrArg (fst m n) (DFunLike.congr_fun hcomm (inr m n w₂)))
  have hoff2 : ∀ w₁, snd m n (f' (inl m n w₁)) = 0 := fun w₁ ↦ eq_zero_of_neg_eq'
    (by simpa using (congrArg (snd m n) (DFunLike.congr_fun hcomm (inl m n w₁))).symm)
  have hdiag : ∀ w₁, fst m n (f' (inl m n w₁)) = fderiv ℝ (fun u₁ ↦ fst m n (f (inl m n u₁)))
      z₁ w₁ := fun w₁ ↦ DFunLike.congr_fun ((fst m n).hasFDerivAt.comp z₁
    (hf_diff.hasFDerivAt.comp z₁ (inl m n).hasFDerivAt)).fderiv.symm w₁
  have hconj : e.toLinearEquiv.toLinearMap ∘ₗ f'.toLinearMap ∘ₗ e.toLinearEquiv.symm.toLinearMap =
      LinearMap.prodMap (fderiv ℝ (fun u₁ ↦ fst m n (f (inl m n u₁))) z₁).toLinearMap
        ((snd m n).toLinearMap ∘ₗ f'.toLinearMap ∘ₗ (inr m n).toLinearMap) :=
    LinearMap.ext fun ⟨w₁, w₂⟩ ↦ Prod.ext
      (by change fst m n (f' (inl m n w₁ + inr m n w₂)) = _
          rw [map_add, map_add, hdiag, hoff1, add_zero]; rfl)
      (by change snd m n (f' (inl m n w₁ + inr m n w₂)) = _
          rw [map_add, map_add, hoff2, zero_add]; rfl)
  rw [ContinuousLinearMap.det, ← LinearMap.det_conj f'.toLinearMap e.toLinearEquiv, hconj,
    LinearMap.det_prodMap, ContinuousLinearMap.det]

private noncomputable def coordBeta (x : EProd m n) : EProd m n →L[ℝ] ℝ :=
  (1 / ‖snd m n x‖ ^ 2) • (innerSL ℝ (snd m n x)).comp (snd m n)
private lemma coordBeta_self {x : EProd m n} (hx : snd m n x ≠ 0) : coordBeta x x = 1 := by
  simp only [coordBeta, smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    real_inner_self_eq_norm_sq, smul_eq_mul, one_div]
  exact inv_mul_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))
private noncomputable def scaleSndCLE (m n : ℕ) (c : ℝ) (hc : c ≠ 0) : EProd m n ≃L[ℝ] EProd m n :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun w ↦ inl m n (fst m n w) + c • inr m n (snd m n w)
      invFun := fun w ↦ inl m n (fst m n w) + c⁻¹ • inr m n (snd m n w)
      left_inv := fun w ↦ eProd_ext (by simp) (by simp [inv_smul_smul₀ hc])
      right_inv := fun w ↦ eProd_ext (by simp) (by simp [smul_inv_smul₀ hc])
      map_add' := fun _ _ ↦ eProd_ext (by simp) (by simp [smul_add])
      map_smul' := fun r w ↦ eProd_ext (by simp) (by simp [smul_comm c r (snd m n w)]) }
@[simp] private lemma snd_scale (c : ℝ) (hc : c ≠ 0) (w : EProd m n) :
    snd m n (scaleSndCLE m n c hc w) = c • snd m n w := by simp [scaleSndCLE]

private lemma step_perturb_near_point (x : EProd m n) {K C : Set (EProd m n)} (hK : IsCompact K)
    (hC : IsCompact C) {f : EProd m n → EProd m n} (hf_cd : ContDiff ℝ ⊤ f) (hf_eq : ∀ z,
    f (flipS m n z) = flipS m n (f z)) (hf_reg : ∀ z ∈ C, f z = 0 → (fderiv ℝ f z).det ≠ 0)
    {δ : ℝ} (hδ : 0 < δ) : ∃ h : EProd m n → EProd m n, ContDiff ℝ ⊤ h ∧ (∀ z, h (flipS m n z) =
    flipS m n (h z)) ∧ (∀ z ∈ K, ‖h z - f z‖ < δ) ∧ (∀ z ∈ C ∪ (K ∩ closure {w | (3 / 4 : ℝ) <
    coordBeta x w}), h z = 0 → (fderiv ℝ h z).det ≠ 0) := by
  let β := coordBeta x; let Vx : Set (EProd m n) := {z | (1 / 2 : ℝ) < β z}
  have hβ_flip : ∀ z, β (flipS m n z) = -β z := fun z ↦ by simp [β, coordBeta, inner_neg_right]
  have hVx_open : IsOpen Vx := isOpen_lt continuous_const β.continuous
  have hUx_cl : closure {z | (3 / 4 : ℝ) < β z} ⊆ Vx := (closure_minimal (s := {z | (3 / 4 : ℝ) <
    β z}) (t := {z | (3 / 4 : ℝ) ≤ β z}) (fun z (hz : (3 / 4 : ℝ) < β z) ↦ hz.le) (isClosed_le
    continuous_const β.continuous)).trans fun z (hz : (3 / 4 : ℝ) ≤ β z) ↦ show (1 / 2 : ℝ) <
    β z by linarith
  let L : EProd m n → EProd m n →L[ℝ] EProd m n := fun y ↦ β.smulRight (inr m n (snd m n y))
  let A : EProd m n → EProd m n → EProd m n := fun y z ↦ inl m n (fst m n y) + L y z
  have hA_deriv : ∀ y z, HasFDerivAt (A y) (L y) z := fun y z ↦ (L y).hasFDerivAt.const_add _
  have hL_cont : Continuous L := (ContinuousLinearMap.smulRightL ℝ (EProd m n) (EProd m n)
    β).continuous.comp ((inr m n).continuous.comp (snd m n).continuous)
  have hA_cont : Continuous (fun p : EProd m n × EProd m n ↦ A p.2 p.1) := by fun_prop
  let H : EProd m n × EProd m n → ℝ := fun p ↦ ‖f p.1 - A p.2 p.1‖ + |(fderiv ℝ f p.1 - L p.2).det|
  have hH_cont : Continuous H := ((hf_cd.continuous.comp continuous_fst).sub hA_cont).norm.add
    (ContinuousLinearMap.continuous_det.comp (((hf_cd.continuous_fderiv (by simp)).comp
      continuous_fst).sub (hL_cont.comp continuous_snd))).abs
  obtain ⟨_, v₁, _, hv₁_open, hKu₁, h0v₁, huv₁⟩ := generalized_tube_lemma hK (isCompact_singleton
    (x := (0 : EProd m n))) (isOpen_lt hA_cont.norm continuous_const) fun p ⟨_, hp2⟩ ↦ by
      rw [Set.mem_singleton_iff] at hp2; simpa [A, L, hp2] using hδ
  obtain ⟨_, v₂, _, hv₂_open, hCu₂, h0v₂, huv₂⟩ := generalized_tube_lemma hC (isCompact_singleton
    (x := (0 : EProd m n))) (isOpen_lt continuous_const hH_cont) fun p ⟨hz, hp2⟩ ↦ by
      rw [Set.mem_singleton_iff] at hp2; have hA0 : A 0 p.1 = 0 := by simp [A, L]
      have hL0 : L 0 = 0 := by ext w; simp [L]
      change 0 < H (p.1, p.2); simp only [H, hp2, hA0, hL0, sub_zero]
      rcases eq_or_ne (f p.1) 0 with hf0 | hf0
      · exact lt_of_lt_of_le (abs_pos.mpr (hf_reg _ hz hf0)) (le_add_of_nonneg_left (norm_nonneg _))
      · exact lt_of_lt_of_le (norm_pos_iff.mpr hf0) (le_add_of_nonneg_right (abs_nonneg _))
  obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.mp (hv₁_open.inter hv₂_open) 0 ⟨h0v₁ rfl, h0v₂ rfl⟩
  let Ψ : EProd m n → EProd m n := fun z ↦ inl m n (fst m n (f z)) + (β z)⁻¹ • inr m n
    (snd m n (f z))
  let Ψ' : EProd m n → EProd m n →L[ℝ] EProd m n := fun z ↦ ((inl m n).comp (fst m n)).comp
    (fderiv ℝ f z) + ((β z)⁻¹ • ((inr m n).comp (snd m n)).comp (fderiv ℝ f z) +
      ((-(β z ^ 2)⁻¹) • β).smulRight (inr m n (snd m n (f z))))
  have hΨ_deriv : ∀ z ∈ Vx, HasFDerivAt Ψ (Ψ' z) z := fun z hz ↦ by
    have hz_ne : β z ≠ 0 := by change (1 / 2 : ℝ) < β z at hz; linarith
    have hfz := (hf_cd.differentiable (by simp) z).hasFDerivAt
    have hinv : HasFDerivAt (fun w ↦ (β w)⁻¹) ((-(β z ^ 2)⁻¹) • β) z := (by ext w; simp
      [smul_eq_mul, mul_comm] : ((1 : ℝ →L[ℝ] ℝ).smulRight (-(β z ^ 2)⁻¹)).comp β =
      (-(β z ^ 2)⁻¹) • β) ▸ (hasDerivAt_inv hz_ne).hasFDerivAt.comp z β.hasFDerivAt
    exact (((inl m n).comp (fst m n)).hasFDerivAt.comp z hfz).add (hinv.smul
      (((inr m n).comp (snd m n)).hasFDerivAt.comp z hfz))
  obtain ⟨y, hy_norm, hy_reg⟩ := Dynamics.exists_regular_value_sub_lt hVx_open hΨ_deriv hη
  refine ⟨fun z ↦ f z - A y z, hf_cd.sub (contDiff_const.add (L y).contDiff), fun z ↦ ?_,
    fun z hz ↦ ?_, fun z hz hzero ↦ ?_⟩
  · dsimp only; rw [hf_eq, (flipS m n).map_sub]; congr 1
    exact eProd_ext (by simp [A, L]) (by simp [A, L, hβ_flip])
  · have h1 := huv₁ (Set.mk_mem_prod (hKu₁ hz) (hball (mem_ball_zero_iff.mpr hy_norm)).1)
    change ‖A y z‖ < δ at h1; rwa [sub_sub_cancel_left, norm_neg]
  · have hsub_fd : fderiv ℝ (fun z ↦ f z - A y z) z = fderiv ℝ f z - L y :=
      ((hf_cd.differentiable (by simp) z).hasFDerivAt.sub (hA_deriv y z)).fderiv
    rw [hsub_fd]; rcases hz with hzC | ⟨_, hzU⟩
    · have hpos := huv₂ (Set.mk_mem_prod (hCu₂ hzC) (hball (mem_ball_zero_iff.mpr hy_norm)).2)
      change 0 < H (z, y) at hpos; simp only [H, show f z - A y z = 0 from hzero, norm_zero,
        zero_add] at hpos; exact abs_pos.mp hpos
    · have hzV : z ∈ Vx := hUx_cl hzU; have hfz_eq : f z = A y z := sub_eq_zero.mp hzero
      have hz_ne : β z ≠ 0 := by change (1 / 2 : ℝ) < β z at hzV; linarith
      have hΨdet := hy_reg z hzV (eProd_ext (by simp [Ψ, hfz_eq, A, L])
        (by simp [Ψ, hfz_eq, A, L, inv_smul_smul₀ hz_ne]))
      have hcomp : (fderiv ℝ f z - L y).toLinearMap =
          (scaleSndCLE m n (β z) hz_ne).toLinearMap ∘ₗ (Ψ' z).toLinearMap := by
        refine LinearMap.ext fun w ↦ eProd_ext (by simp [scaleSndCLE, Ψ', L, hfz_eq, A]) ?_
        have hsc1 : (β z)⁻¹ * β z = 1 := inv_mul_cancel₀ hz_ne; have hsc2 : (β z ^ 2)⁻¹ * β w *
          β z * β z = β w := by field_simp [hz_ne]
        simp [Ψ', hfz_eq, A, L, smul_smul, hsc1, hsc2, sub_eq_add_neg]
      rw [ContinuousLinearMap.det, hcomp, LinearMap.det_comp, ← LinearEquiv.coe_det]
      exact mul_ne_zero (Units.ne_zero _) hΨdet

private lemma exists_contDiff_equivariant_regular {U : Set (EProd m n)}
    (hU_bdd : Bornology.IsBounded U) {R : EProd m n → EProd m n} (hR_cd : ContDiff ℝ ⊤ R)
    (hR_eq : ∀ z, R (flipS m n z) = flipS m n (R z)) (hR_fix_reg : ∀ z ∈ closure U,
    snd m n z = 0 → R z = 0 → (fderiv ℝ R z).det ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ h : EProd m n → EProd m n, ContDiff ℝ ⊤ h ∧ (∀ z, h (flipS m n z) = flipS m n (h z)) ∧
      (∀ z ∈ closure U, ‖h z - R z‖ < ε) ∧
      (∀ z ∈ closure U, h z = 0 → (fderiv ℝ h z).det ≠ 0) := by classical
  let K := closure U; have hK : IsCompact K := hU_bdd.isCompact_closure
  let Kbad : Set (EProd m n) := {z ∈ K | R z = 0 ∧ (fderiv ℝ R z).det = 0}
  have hKbad_cpt : IsCompact Kbad := hK.of_isClosed_subset
    (hK.isClosed.inter ((isClosed_singleton.preimage hR_cd.continuous).inter
      (isClosed_singleton.preimage
        (ContinuousLinearMap.continuous_det.comp (hR_cd.continuous_fderiv (by simp))))))
    fun _ hz ↦ hz.1
  let Ux : EProd m n → Set (EProd m n) := fun x ↦ {z | (3 / 4 : ℝ) < coordBeta x z}
  obtain ⟨s₀, hs_cov⟩ := hKbad_cpt.elim_finite_subcover (fun x : Kbad ↦ Ux x.1)
    (fun x ↦ isOpen_lt continuous_const (coordBeta x.1).continuous)
    fun x ⟨hzK, hzR, hzdet⟩ ↦ Set.mem_iUnion.mpr ⟨⟨x, hzK, hzR, hzdet⟩, by
      have hne : snd m n x ≠ 0 := fun h0 ↦ (hR_fix_reg x hzK h0 hzR) hzdet
      change (3 / 4 : ℝ) < coordBeta x x; rw [coordBeta_self hne]; norm_num⟩
  let s : Finset (EProd m n) := s₀.image Subtype.val; let C₀ : Set (EProd m n) := K \ ⋃ x ∈ s, Ux x
  have hsK : (↑s : Set (EProd m n)) ⊆ Kbad := fun z hz ↦ by
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hz) with ⟨x, _, rfl⟩; exact x.2
  have hs_cov' : Kbad ⊆ ⋃ x ∈ s, Ux x := fun z hz ↦ by
    obtain ⟨x, hxs, hzx⟩ := Set.mem_iUnion₂.mp (hs_cov hz)
    exact Set.mem_biUnion (Finset.mem_image_of_mem _ hxs) hzx
  have hC₀_cpt : IsCompact C₀ := hK.of_isClosed_subset (hK.isClosed.sdiff
    (isOpen_biUnion fun x _ ↦ isOpen_lt continuous_const (coordBeta x).continuous)) Set.sdiff_subset
  have hind : ∀ t : Finset (EProd m n), (↑t : Set (EProd m n)) ⊆ Kbad →
      ∀ δ > 0, ∃ h : EProd m n → EProd m n, ContDiff ℝ ⊤ h ∧
        (∀ z, h (flipS m n z) = flipS m n (h z)) ∧ (∀ z ∈ K, ‖h z - R z‖ < δ) ∧
        (∀ z ∈ C₀ ∪ (K ∩ ⋃ x ∈ t, closure (Ux x)), h z = 0 → (fderiv ℝ h z).det ≠ 0) := by
    intro t; induction t using Finset.induction with
    | empty =>
      intro _ δ hδ; refine ⟨R, hR_cd, hR_eq, fun z _ ↦ by simpa using hδ, fun z hz hRz hdet ↦ ?_⟩
      rcases hz with ⟨hzK, hznU⟩ | ⟨_, hzu⟩
      · exact let ⟨x, hxs, hzx⟩ := Set.mem_iUnion₂.mp (hs_cov' ⟨hzK, hRz, hdet⟩)
          hznU (Set.mem_biUnion hxs hzx)
      · simp at hzu
    | insert x t _ ih =>
      intro hxt δ hδ; obtain ⟨h₁, hh₁_cd, hh₁_eq, hh₁_close, hh₁_reg⟩ := ih ((Finset.coe_subset.mpr
        (Finset.subset_insert x t)).trans hxt) (δ / 2) (half_pos hδ)
      have hC_cpt : IsCompact (C₀ ∪ (K ∩ ⋃ y ∈ t, closure (Ux y))) := hC₀_cpt.union
        (hK.of_isClosed_subset (hK.isClosed.inter (isClosed_biUnion_finset fun _ _ ↦
          isClosed_closure)) Set.inter_subset_left)
      obtain ⟨h₂, hh₂_cd, hh₂_eq, hh₂_close, hh₂_reg⟩ := step_perturb_near_point x hK hC_cpt hh₁_cd
        hh₁_eq hh₁_reg (half_pos hδ)
      refine ⟨h₂, hh₂_cd, hh₂_eq, fun z hz ↦ ?_, fun z hz hzero ↦ ?_⟩
      · have h1 := norm_add_le (h₂ z - h₁ z) (h₁ z - R z); rw [sub_add_sub_cancel] at h1
        linarith [hh₂_close z hz, hh₁_close z hz]
      · rcases hz with hzC | ⟨hzK, hzu⟩
        · exact hh₂_reg z (Or.inl (Or.inl hzC)) hzero
        · rcases Set.mem_iUnion₂.mp hzu with ⟨y, hy, hzy⟩; exact hh₂_reg z ((Finset.mem_insert.mp
            hy).elim (fun h ↦ Or.inr ⟨hzK, h ▸ hzy⟩) fun h ↦ Or.inl (Or.inr ⟨hzK, Set.mem_biUnion h
            hzy⟩)) hzero
  obtain ⟨h, hh_cd, hh_eq, hh_close, hh_reg⟩ := hind s hsK ε hε
  exact ⟨h, hh_cd, hh_eq, hh_close, fun z hz ↦ hh_reg z (by
    by_cases hzu : z ∈ ⋃ x ∈ s, Ux x
    · rcases Set.mem_iUnion₂.mp hzu with ⟨x, hxs, hzx⟩
      exact Or.inr ⟨hz, Set.mem_biUnion hxs (subset_closure hzx)⟩
    · exact Or.inl ⟨hz, hzu⟩)⟩

private lemma equivariant_smooth_regular_on_fixed {U : Set (EProd m n)} (hU_open : IsOpen U)
    (hU_bdd : Bornology.IsBounded U) (hU_inv : ∀ z ∈ U, flipS m n z ∈ U)
    {g : EProd m n → EProd m n} (hg_cont : ContinuousOn g (closure U)) (hg_eq : ∀ z,
    g (flipS m n z) = flipS m n (g z)) (hg_fr : (0 : EProd m n) ∉ g '' frontier U) :
    ∃ (η : ℝ) (R : EProd m n → EProd m n), 0 < η ∧ ContDiff ℝ ⊤ R ∧ (∀ z, R (flipS m n z) =
      flipS m n (R z)) ∧ (∀ z ∈ frontier U, ‖R z - g z‖ + η ≤ ‖g z‖) ∧
      (∀ z ∈ closure U, snd m n z = 0 → R z = 0 → (fderiv ℝ R z).det ≠ 0) := by classical
  obtain ⟨k, hk, hk_le⟩ := exists_pos_le_norm_frontier hU_bdd hg_cont hg_fr
  let η : ℝ := k / 4; have hη_eq : η = k / 4 := rfl; have hη : 0 < η := by positivity
  obtain ⟨P, hP_cd, hP_close⟩ :=
    Dynamics.exists_contDiff_norm_sub_lt_of_isCompact hU_bdd.isCompact_closure hg_cont hη
  let Peq : EProd m n → EProd m n := fun z ↦ (1 / 2 : ℝ) • (P z + flipS m n (P (flipS m n z)))
  have hPeq_cd : ContDiff ℝ ⊤ Peq := (contDiff_const (c := (1 / 2 : ℝ))).smul
    (hP_cd.add ((flipS m n).contDiff.comp (hP_cd.comp (flipS m n).contDiff)))
  have hPeq_eq : ∀ z, Peq (flipS m n z) = flipS m n (Peq z) := fun z ↦ by
    simp only [Peq, flipS_flipS, map_smul, map_add]; rw [add_comm ((flipS m n) (P z))]
  have hPeq_close : ∀ z ∈ closure U, ‖Peq z - g z‖ < η := fun z hz ↦ by
    let d := P (flipS m n z) - g (flipS m n z)
    have heq : Peq z - g z = (1 / 2 : ℝ) • ((P z - g z) + flipS m n d) := by
      simp only [Peq, d, hg_eq, map_sub, flipS_flipS]; module
    rw [heq, norm_smul, Real.norm_of_nonneg (by positivity)]
    have h1 := norm_add_le (P z - g z) (flipS m n d)
    have hfn : ‖flipS m n d‖ = ‖d‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), eProd_norm_sq, eProd_norm_sq]
      simp
    linarith [hP_close z hz, hP_close _ (closure_mono (Set.image_subset_iff.mpr hU_inv)
      (image_closure_subset_closure_image (flipS m n).continuous ⟨z, hz, rfl⟩))]
  let U₁ : Set (Euc m) := {z₁ | inl m n z₁ ∈ U}
  let P₁ : Euc m → Euc m := fun z₁ ↦ fst m n (Peq (inl m n z₁))
  have hU₁_open : IsOpen U₁ := hU_open.preimage (inl m n).continuous
  have hP₁_cd : ContDiff ℝ ⊤ P₁ := (fst m n).contDiff.comp (hPeq_cd.comp (inl m n).contDiff)
  obtain ⟨y₁, hy₁_norm, hy₁_reg⟩ := Dynamics.exists_regular_value_sub_lt hU₁_open
    (fun z₁ _ ↦ (hP₁_cd.differentiable (by simp) z₁).hasFDerivAt) hη
  let Q : EProd m n → EProd m n := fun z ↦ Peq z - inl m n y₁
  have hQ_cd : ContDiff ℝ ⊤ Q := hPeq_cd.sub contDiff_const
  have hQ_eq : ∀ z, Q (flipS m n z) = flipS m n (Q z) := fun z ↦ by
    simp only [Q, map_sub, hPeq_eq, flipS_inl]
  have hQ_close : ∀ z ∈ closure U, ‖Q z - g z‖ < 2 * η := fun z hz ↦ by
    have h1 : ‖Q z - g z‖ ≤ ‖Peq z - g z‖ + ‖y₁‖ := norm_inl y₁ ▸ by
      simpa [Q, sub_right_comm] using norm_sub_le (Peq z - g z) (inl m n y₁)
    linarith [hPeq_close z hz, hy₁_norm]
  have hQ₁_fr : (0 : Euc m) ∉ (fun z₁ ↦ P₁ z₁ - y₁) '' frontier U₁ := by
    rintro ⟨z₁, hz₁, hz₁0⟩; have hz_fr := inl_mem_frontier hU_open hz₁
    have hQ0 := inl_eq_zero hQ_eq (by simpa [Q, P₁] using hz₁0); have h2 := hQ_close _
      (frontier_subset_closure hz_fr); rw [hQ0, zero_sub, norm_neg] at h2; linarith [hk_le _ hz_fr]
  have hZ₁_fin : {z₁ ∈ U₁ | P₁ z₁ - y₁ = 0}.Finite := TauCeti.finite_zeros_of_hasFDerivAt
    hU₁_open (isBounded_fixedSlice hU_bdd) (hP₁_cd.sub contDiff_const).continuous.continuousOn
    hQ₁_fr (fun z₁ _ _ ↦ (hP₁_cd.differentiable (by simp) z₁).hasFDerivAt.sub_const y₁)
    (fun z₁ hz₁ h0 ↦ hy₁_reg z₁ hz₁ (sub_eq_zero.mp h0))
  obtain ⟨C_bdd, hC_bdd⟩ := hU_bdd.closure.subset_closedBall (0 : EProd m n)
  let M_bdd : ℝ := max C_bdd 1; have hM_pos : 0 < M_bdd := by positivity
  let A₂₂ : Euc m → Module.End ℝ (Euc n) := fun z₁ ↦ (snd m n).toLinearMap ∘ₗ
    (fderiv ℝ Q (inl m n z₁)).toLinearMap ∘ₗ (inr m n).toLinearMap
  let b₂ := Module.finBasis ℝ (Euc n); let mat := fun z₁ ↦ LinearMap.toMatrix b₂ b₂ (-A₂₂ z₁)
  let poly : Polynomial ℝ := ∏ z₁ ∈ hZ₁_fin.toFinset, (mat z₁).charpoly
  obtain ⟨ε, ⟨hε_pos, hε_lt⟩, hε_not_root⟩ := ((Set.Ioo_infinite (div_pos hη hM_pos)).sdiff
    poly.roots.toFinset.finite_toSet).nonempty
  let R : EProd m n → EProd m n := fun z ↦ Q z + ε • inr m n (snd m n z)
  have hR_close : ∀ z ∈ closure U, ‖R z - g z‖ < 3 * η := fun z hz ↦ by
    have hsnd_le : ‖snd m n z‖ ≤ ‖z‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), eProd_norm_sq]; simp
    have hsnd : ‖snd m n z‖ ≤ M_bdd :=
      hsnd_le.trans ((mem_closedBall_zero_iff.mp (hC_bdd hz)).trans (le_max_left _ _))
    have hmul : ε * ‖snd m n z‖ < η := (mul_le_mul_of_nonneg_left hsnd hε_pos.le).trans_lt
      ((mul_lt_mul_of_pos_right hε_lt hM_pos).trans_eq (div_mul_cancel₀ η hM_pos.ne'))
    have h1 : ‖R z - g z‖ ≤ ‖Q z - g z‖ + ‖ε • inr m n (snd m n z)‖ := by
      simpa [R, add_sub_right_comm] using norm_add_le (Q z - g z) (ε • inr m n (snd m n z))
    rw [norm_smul, Real.norm_of_nonneg hε_pos.le, show ‖inr m n (snd m n z)‖ = ‖snd m n z‖ by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), eProd_norm_sq]; simp] at h1
    linarith [hQ_close z hz]
  have hR_cd : ContDiff ℝ ⊤ R := hQ_cd.add ((contDiff_const (c := ε)).smul
    ((inr m n).contDiff.comp (snd m n).contDiff))
  have hR_eq : ∀ z, R (flipS m n z) = flipS m n (R z) := fun z ↦ by
    simp only [R, map_add, map_smul, hQ_eq, snd_flip, smul_neg, flipS_inr, map_neg]
  refine ⟨η, R, hη, hR_cd, hR_eq, fun z hz ↦ ?_, fun z hz hzsnd hzR ↦ ?_⟩
  · linarith [hR_close z (frontier_subset_closure hz), hk_le z hz]
  · have hzU : z ∈ U := by
      by_contra hz_not
      have hlt := (hR_close z hz).trans_le
        (by linarith [hk_le z (hU_open.frontier_eq ▸ ⟨hz, hz_not⟩)] : 3 * η ≤ ‖g z‖)
      rw [hzR, zero_sub, norm_neg] at hlt; exact hlt.false
    let z₁ := fst m n z; have hzinl : inl m n z₁ = z := eProd_ext (by simp [z₁]) (by simp [hzsnd])
    have hz₁U : z₁ ∈ U₁ := by change inl m n z₁ ∈ U; rwa [hzinl]
    have hz₁0 : P₁ z₁ - y₁ = 0 := by simpa [R, Q, P₁, z₁, hzinl] using congrArg (fst m n) hzR
    have hdet₁ : (fderiv ℝ (fun u₁ ↦ fst m n (R (inl m n u₁))) z₁).det ≠ 0 := by
      rw [show (fun u₁ ↦ fst m n (R (inl m n u₁))) = fun u₁ ↦ P₁ u₁ - y₁ from funext fun u₁ ↦
        by simp [R, Q, P₁], ((hP₁_cd.differentiable (by simp) z₁).hasFDerivAt.sub_const
        y₁).fderiv]; exact hy₁_reg z₁ hz₁U (sub_eq_zero.mp hz₁0)
    let D₂₂ := (snd m n).toLinearMap ∘ₗ (fderiv ℝ R (inl m n z₁)).toLinearMap ∘ₗ
      (inr m n).toLinearMap
    have hdet₂ : D₂₂.det ≠ 0 := by
      have hnot : ¬ poly.IsRoot ε := fun hr ↦ hε_not_root (Finset.mem_coe.mpr
        (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (Polynomial.monic_prod_of_monic _ _
          fun z₁ _ ↦ Matrix.charpoly_monic (mat z₁)).ne_zero).mpr hr)))
      have heval : (mat z₁).charpoly.eval ε ≠ 0 := fun h0 ↦ hnot <| by
        rw [Polynomial.IsRoot, Polynomial.eval_prod]
        exact Finset.prod_eq_zero (hZ₁_fin.mem_toFinset.mpr ⟨hz₁U, hz₁0⟩) h0
      have hR_deriv : fderiv ℝ R (inl m n z₁) = fderiv ℝ Q (inl m n z₁) +
          ε • (inr m n).comp (snd m n) := ((hQ_cd.differentiable (by simp) _).hasFDerivAt.add
        (ε • (inr m n).comp (snd m n)).hasFDerivAt).fderiv
      rw [Matrix.eval_charpoly, show Matrix.scalar _ ε - mat z₁ = LinearMap.toMatrix b₂ b₂ D₂₂
          from by rw [show D₂₂ = A₂₂ z₁ + ε • LinearMap.id from LinearMap.ext fun w₂ ↦ by
            simp [D₂₂, hR_deriv, A₂₂]]; simp only [mat, map_add, map_neg, map_smul,
            LinearMap.toMatrix_id]; ext i j; by_cases hij : i = j <;> simp [Matrix.diagonal,
            hij, add_comm], LinearMap.det_toMatrix] at heval; exact heval
    rw [← hzinl, det_fderiv_inl_eq_mul z₁ (hR_cd.differentiable (by simp) _) hR_eq]
    exact mul_ne_zero hdet₁ hdet₂

private lemma brouwerDegree_coordinate_mod_two {U : Set (EProd m n)} (hU_open : IsOpen U)
    (hU_bdd : Bornology.IsBounded U) (hU_inv : ∀ z ∈ U, flipS m n z ∈ U)
    {g : EProd m n → EProd m n} (hg_cont : ContinuousOn g (closure U)) (hg_eq : ∀ z,
    g (flipS m n z) = flipS m n (g z)) (hg_fr : (0 : EProd m n) ∉ g '' frontier U) :
    let U₁ : Set (Euc m) := {z₁ | inl m n z₁ ∈ U}
    let g₁ : Euc m → Euc m := fun z₁ ↦ fst m n (g (inl m n z₁))
    (2 : ℤ) ∣ (TauCeti.brouwerDegree g U 0 - TauCeti.brouwerDegree g₁ U₁ 0) := by classical
  intro U₁ g₁; obtain ⟨η, R, hη, hR_cd, hR_eq, hR_rouche, hR_fix_reg⟩ :=
    equivariant_smooth_regular_on_fixed hU_open hU_bdd hU_inv hg_cont hg_eq hg_fr
  obtain ⟨mR, hmR, hmR_le⟩ := exists_pos_le_norm_frontier hU_bdd hR_cd.continuous.continuousOn
    fun ⟨z, hz, hz0⟩ ↦ by have hle := hR_rouche z hz; rw [hz0, zero_sub, norm_neg] at hle; linarith
  obtain ⟨h, hh_cd, hh_eq, hh_close, hh_reg⟩ :=
    exists_contDiff_equivariant_regular hU_bdd hR_cd hR_eq hR_fix_reg (lt_min hmR hη)
  have hh_fr : (0 : EProd m n) ∉ h '' frontier U := fun ⟨z, hz, hz0⟩ ↦ by
    have hlt := (hh_close z (frontier_subset_closure hz)).trans_le ((min_le_left _ _).trans
      (hmR_le z hz)); rw [hz0, zero_sub, norm_neg] at hlt; exact hlt.false
  have hhg_fr : ∀ z ∈ frontier U, ‖h z - g z‖ < ‖g z‖ := fun z hz ↦ by
    have h1 := (hh_close z (frontier_subset_closure hz)).trans_le (min_le_right _ _)
    linarith [hR_rouche z hz, norm_sub_le_norm_sub_add_norm_sub (h z) (R z) (g z)]
  let h₁ : Euc m → Euc m := fun z₁ ↦ fst m n (h (inl m n z₁))
  have hU₁_open : IsOpen U₁ := hU_open.preimage (inl m n).continuous
  have hU₁_bdd : Bornology.IsBounded U₁ := isBounded_fixedSlice hU_bdd
  have hg₁_cont : ContinuousOn g₁ (closure U₁) := (fst m n).continuous.comp_continuousOn <|
    hg_cont.comp (inl m n).continuous.continuousOn fun _ hz₁ ↦ inl_mem_closure hz₁
  have hh₁_cd : ContDiff ℝ ⊤ h₁ := (fst m n).contDiff.comp (hh_cd.comp (inl m n).contDiff)
  have hh₁_fr : (0 : Euc m) ∉ h₁ '' frontier U₁ := fun ⟨z₁, hz₁, hz₁0⟩ ↦
    hh_fr ⟨inl m n z₁, inl_mem_frontier hU_open hz₁, inl_eq_zero hh_eq hz₁0⟩
  have hh₁_reg : ∀ z₁ ∈ U₁, h₁ z₁ = 0 → (fderiv ℝ h₁ z₁).det ≠ 0 := fun z₁ hz₁ hz₁0 ↦ by
    have hdet := hh_reg (inl m n z₁) (subset_closure hz₁) (inl_eq_zero hh_eq hz₁0); rw
      [det_fderiv_inl_eq_mul z₁ (hh_cd.differentiable (by simp) _) hh_eq] at hdet; exact
      left_ne_zero_of_mul hdet
  let hd := fun z (_ : z ∈ U) (_ : h z = 0) ↦ (hh_cd.differentiable (by simp) z).hasFDerivAt
  let hr := fun z (hz : z ∈ U) ↦ hh_reg z (subset_closure hz)
  let hd₁ := fun z₁ (_ : z₁ ∈ U₁) (_ : h₁ z₁ = 0) ↦
    (hh₁_cd.differentiable (by simp) z₁).hasFDerivAt
  have hh₁g₁_fr : ∀ z₁ ∈ frontier U₁, ‖h₁ z₁ - g₁ z₁‖ < ‖g₁ z₁‖ := fun z₁ hz₁ ↦ by
    have hsub : h₁ z₁ - g₁ z₁ = fst m n (h (inl m n z₁) - g (inl m n z₁)) := (map_sub _ _ _).symm
    have h1 : ‖h₁ z₁ - g₁ z₁‖ ≤ ‖h (inl m n z₁) - g (inl m n z₁)‖ := by
      rw [hsub, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), eProd_norm_sq]; simp
    have h2 : ‖g₁ z₁‖ = ‖g (inl m n z₁)‖ := by
      rw [← norm_inl (g₁ z₁), show inl m n (g₁ z₁) = g (inl m n z₁) from
        eProd_ext (by simp [g₁]) (by simp [snd_eq_zero hg_eq z₁])]
    simpa [h2] using h1.trans_lt (hhg_fr _ (inl_mem_frontier hU_open hz₁))
  rw [TauCeti.brouwerDegree_eq_of_norm_sub_lt hU_open hU_bdd hg_cont hh_cd.continuous.continuousOn
    (fun z hz ↦ by simpa using hhg_fr z hz),
    TauCeti.brouwerDegree_eq_of_norm_sub_lt hU₁_open hU₁_bdd hg₁_cont
      hh₁_cd.continuous.continuousOn (fun z₁ hz₁ ↦ by simpa using hh₁g₁_fr z₁ hz₁),
    TauCeti.brouwerDegree_eq_sum_sign_det hU_open hU_bdd hh_cd.continuous.continuousOn hh_fr hd hr,
    TauCeti.brouwerDegree_eq_sum_sign_det hU₁_open hU₁_bdd hh₁_cd.continuous.continuousOn hh₁_fr
      hd₁ hh₁_reg]
  let Z := (TauCeti.finite_zeros_of_hasFDerivAt hU_open hU_bdd hh_cd.continuous.continuousOn
    hh_fr hd hr).toFinset
  let Z₁ := (TauCeti.finite_zeros_of_hasFDerivAt hU₁_open hU₁_bdd hh₁_cd.continuous.continuousOn
    hh₁_fr hd₁ hh₁_reg).toFinset
  let σ : EProd m n → ℤ := fun z ↦ (SignType.sign (fderiv ℝ h z).det : ℤ)
  let σ₁ : Euc m → ℤ := fun z₁ ↦ (SignType.sign (fderiv ℝ h₁ z₁).det : ℤ)
  rw [← Finset.sum_filter_add_sum_filter_not Z (fun z ↦ snd m n z = 0), add_sub_right_comm]
  refine dvd_add ?_ ?_
  · rw [(Finset.sum_bij (fun (z₁ : Euc m) (_ : z₁ ∈ Z₁) ↦ inl m n z₁) (fun z₁ hz₁ ↦ by
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hz₁; rw [Finset.mem_filter,
        Set.Finite.mem_toFinset, Set.mem_ofPred_eq]; exact ⟨⟨hz₁.1, inl_eq_zero hh_eq hz₁.2⟩,
        by simp⟩) (fun _ _ _ _ heq ↦ by simpa using congrArg (fst m n) heq) (fun z hz ↦ by
      rw [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hz
      have hzinl : inl m n (fst m n z) = z := eProd_ext (by simp) (by simp [hz.2])
      exact ⟨fst m n z, by rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]; exact ⟨by
        change inl m n (fst m n z) ∈ U; rw [hzinl]; exact hz.1.1, by simp [h₁, hzinl,
        hz.1.2]⟩, hzinl⟩) (fun _ _ ↦ rfl)).symm, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun z₁ hz₁ ↦ ?_
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hz₁; exact sign_det_sub_sign_det_dvd_two _ _
      (hh_reg _ (subset_closure hz₁.1) (inl_eq_zero hh_eq hz₁.2)) (hh₁_reg z₁ hz₁.1 hz₁.2)
  · refine dvd_two_sum_of_involution (flipS m n) σ _ (fun z hz ↦ by
      rw [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hz ⊢
      exact ⟨⟨hU_inv z hz.1.1, by rw [hh_eq, hz.1.2, map_zero]⟩, by simp [hz.2]⟩)
      (fun z _ ↦ flipS_flipS z) (fun z hz heq ↦ (Finset.mem_filter.mp hz).2
        (eq_zero_of_neg_eq' (by simpa using congrArg (snd m n) heq)))
      (fun z _ ↦ by simp only [σ, det_fderiv_flipS (hh_cd.differentiable (by simp)) hh_eq z])
end

/-- $\mathbb{Z}/2\mathbb{Z}$-equivariant Brouwer degree parity for linear involutions. -/
theorem tauCeti_brouwerDegree_mod_two_of_linear_involution {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {T : E →ₗ[ℝ] E} (hT : ∀ x : E, T (T x) = x)
    {U : Set E} (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U) (hU_inv : ∀ x ∈ U,
    T x ∈ U) {g : E → E} (hg_cont : ContinuousOn g (closure U)) (hg_eq : ∀ x : E, g (T x) =
    T (g x)) (hg_fr : (0 : E) ∉ g '' frontier U) :
    let EPlus := LinearMap.ker (T - LinearMap.id)
    let UPlus : Set EPlus := {y : EPlus | (y : E) ∈ U}
    let gPlus : EPlus → EPlus := fun y ↦ ⟨g y.1, LinearMap.mem_ker.mpr (sub_eq_zero.mpr (by
      simpa [← hg_eq] using congrArg g (sub_eq_zero.mp (LinearMap.mem_ker.mp y.2))))⟩
    (2 : ℤ) ∣ (TauCeti.brouwerDegree g U 0 - TauCeti.brouwerDegree gPlus UPlus 0) := by classical
  intro EPlus UPlus gPlus; let EMinus := LinearMap.ker (T + LinearMap.id)
  let S : E ≃ₗ[ℝ] EPlus × EMinus :=
    { toFun := fun x ↦
        (⟨(1 / 2 : ℝ) • (x + T x), LinearMap.mem_ker.mpr (by simp [hT x]; abel)⟩,
         ⟨(1 / 2 : ℝ) • (x - T x), LinearMap.mem_ker.mpr (by simp [hT x])⟩)
      invFun := fun uv ↦ uv.1.1 + uv.2.1
      left_inv := fun x ↦ by dsimp; module
      right_inv := fun ⟨u, v⟩ ↦ by
        have hu : T u.1 = u.1 := sub_eq_zero.mp (LinearMap.mem_ker.mp u.2)
        have hv : T v.1 = -v.1 := eq_neg_of_add_eq_zero_left (LinearMap.mem_ker.mp v.2)
        ext <;> simp [hu, hv] <;> module
      map_add' := fun _ _ ↦ by ext <;> simp <;> module
      map_smul' := fun _ _ ↦ by ext <;> simp <;> module }
  let d₁ := Module.finrank ℝ EPlus; let d₂ := Module.finrank ℝ EMinus
  let e₁ := eucLE EPlus; let e₂ := eucLE EMinus
  let Φ : E ≃L[ℝ] EProd d₁ d₂ := (S.trans ((e₁.prodCongr e₂).trans
    (eProdCLE d₁ d₂).symm.toLinearEquiv)).toContinuousLinearEquiv
  let Φ₁ : EPlus ≃L[ℝ] Euc d₁ := e₁.toContinuousLinearEquiv
  have hΦ_eq : ∀ y : E, Φ y = inl d₁ d₂ (e₁ (S y).1) + inr d₁ d₂ (e₂ (S y).2) := fun _ ↦ rfl
  have hΦ_T : ∀ x : E, Φ (T x) = flipS d₁ d₂ (Φ x) := fun x ↦ by
    have hS_T : S (T x) = ((S x).1, -(S x).2) := Prod.ext
      (Subtype.ext (by simp [S, hT x, add_comm])) (Subtype.ext (by simp [S, hT x]; module))
    rw [hΦ_eq (T x), hΦ_eq x, hS_T, map_neg]; exact eProd_ext (by simp) (by simp)
  have hΦ_inl : ∀ u : EPlus, Φ (u : E) = inl d₁ d₂ (Φ₁ u) := fun u ↦ by
    have hu : T u.1 = u.1 := sub_eq_zero.mp (LinearMap.mem_ker.mp u.2)
    have hSu : S (u : E) = (u, 0) := Prod.ext
      (Subtype.ext (by simp [S, hu]; module)) (Subtype.ext (by simp [S, hu]))
    rw [hΦ_eq (u : E), hSu, map_zero, map_zero, add_zero]; rfl
  let U_F : Set (EProd d₁ d₂) := Φ '' U; let g_F : EProd d₁ d₂ → EProd d₁ d₂ := Φ ∘ g ∘ Φ.symm
  have hg_F_cont : ContinuousOn g_F (closure U_F) := (Φ.toHomeomorph.image_closure U).symm ▸
    Φ.continuous.comp_continuousOn (hg_cont.comp Φ.symm.continuous.continuousOn fun _ ⟨x, hx,
      hxy⟩ ↦ hxy ▸ by simpa using hx)
  have hg_F_eq : ∀ z, g_F (flipS d₁ d₂ z) = flipS d₁ d₂ (g_F z) := fun z ↦ by
    obtain ⟨x, rfl⟩ := Φ.surjective z
    dsimp [g_F]
    rw [← hΦ_T x, Φ.symm_apply_apply, Φ.symm_apply_apply, hg_eq x, hΦ_T]
  have hg_F_fr : (0 : EProd d₁ d₂) ∉ g_F '' frontier U_F := by
    rw [show frontier U_F = Φ.toHomeomorph '' frontier U from
      (Φ.toHomeomorph.image_frontier U).symm]
    rintro ⟨_, ⟨x, hx, rfl⟩, hgx⟩
    exact hg_fr ⟨x, hx, Φ.injective (by simpa [g_F] using hgx)⟩
  have himg : Φ₁ '' UPlus = {z₁ | inl d₁ d₂ z₁ ∈ U_F} := by
    ext z₁; simp only [UPlus, U_F, Set.mem_image, Set.mem_ofPred_eq]
    refine ⟨fun ⟨u, hu, hzu⟩ ↦ ⟨u.1, hu, hzu ▸ hΦ_inl u⟩, fun ⟨x, hx, hfx⟩ ↦ ⟨Φ₁.symm z₁,
      ?_, Φ₁.apply_symm_apply z₁⟩⟩
    rwa [show (Φ₁.symm z₁ : E) = x from Φ.injective (by rw [hΦ_inl, Φ₁.apply_symm_apply, hfx])]
  have hmap : Φ₁ ∘ gPlus ∘ Φ₁.symm = fun z₁ ↦ fst d₁ d₂ (g_F (inl d₁ d₂ z₁)) := by
    ext z₁; dsimp [g_F]; rw [← Φ.injective (by rw [hΦ_inl, Φ₁.apply_symm_apply,
      Φ.apply_symm_apply] : Φ (Φ₁.symm z₁ : E) = Φ (Φ.symm (inl d₁ d₂ z₁))),
      hΦ_inl (gPlus (Φ₁.symm z₁)), fst_inl]
  have hU_F_open : IsOpen U_F := Φ.toHomeomorph.isOpen_image.mpr hU_open
  have hU_F_bdd : Bornology.IsBounded U_F :=
    Φ.toContinuousLinearMap.lipschitzWith.isBounded_image hU_bdd
  rw [← TauCeti.brouwerDegree_conj_continuousLinearEquiv Φ g U 0,
    ← TauCeti.brouwerDegree_conj_continuousLinearEquiv Φ₁ gPlus UPlus 0,
    map_zero Φ, map_zero Φ₁, himg, hmap]
  exact brouwerDegree_coordinate_mod_two hU_F_open hU_F_bdd
    (fun z ⟨x, hx, hzx⟩ ↦ hzx ▸ ⟨T x, hU_inv x hx, hΦ_T x⟩) hg_F_cont hg_F_eq hg_F_fr
end Papers.arxiv_2510_10901
