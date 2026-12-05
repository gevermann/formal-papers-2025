module

/- Source paper attribution (adapted work):
Markus Dannemüller and Tim Netzer, "Lifts of Operator Systems",
arXiv:2508.15348 (v1), https://arxiv.org/abs/2508.15348v1,
DOI: 10.4171/jncg/682.
Copyright © 2025 Markus Dannemüller and Tim Netzer.
Licensed under CC BY 4.0: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Provided without warranty (see Section 5 of CC BY 4.0).
This Lean 4 formalization is an AI-generated adaptation of the source paper
and does not imply endorsement by the authors. -/

public import PaperLib.Analysis.OperatorSpace.AbstractOperatorSystem
public import PaperLib.Geometry.RealAlgebraic.SemialgebraicRegularity
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Papers.arxiv_2508_15348.OperatorSystemLifts

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.FieldTheory.IsRealClosed.Real
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.Geometry.RealAlgebraic.CAD.Existence
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Image

/-!
# Noncommutative Sums of Hermitian Squares Characterization

Formalizes the noncommutative sums-of-Hermitian-squares (SOHS) characterization of
`P^d`-lifts for minimal operator systems from Section 4 of Markus Dannemüller and Tim Netzer,
*Lifts of Operator Systems* (`arXiv:2508.15348v1`), together with the facial-reduction
necessity witness showing that unreduced non-proper `P^d`-lifts need not admit direct
Choi–Kraus representations.

## Main declarations

Inside `namespace Papers.arxiv_2508_15348.OperatorSystem`:

- **Noncommutative SOHS characterization**: `exists_ncSohs_of_hasOpSysLift_minimalOpSys`,
  `exists_ncSohs_on_gen_of_hasOpSysLift_minimalOpSys`, `hasOpSysLift_minimalOpSys_of_ncSohs`.
- **Non-proper lift counterexample**: `nonProperLift_no_kraus_extension`.

## Source correspondence

Corresponds to `main.tex` (Section 4, `arXiv:2508.15348v1`):

- `\label{thm:NC_lift_iff_SOHS}` (`lines 225–246`):
  `exists_ncSohs_of_hasOpSysLift_minimalOpSys`,
  `exists_ncSohs_on_gen_of_hasOpSysLift_minimalOpSys`, `hasOpSysLift_minimalOpSys_of_ncSohs`,
  and `nonProperLift_no_kraus_extension`.

## Formalization Notes

- In `\label{thm:NC_lift_iff_SOHS}` (`lines 235–238`), the proof applies Arveson's extension theorem
  and Choi–Kraus to the pullback `S = \gamma^{-1}[P^d]` without first performing facial
  reduction (`nonProperLift_no_kraus_extension`); our formalization supplies this step via
  `exists_hasProperOpSysLift_matrixOpSys_le`.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2508_15348.OperatorSystem

open Set Function Matrix OperatorSpace RealAlgebraic
open scoped ComplexOrder MatrixOrder TensorProduct

/-! ### Section 1: Noncommutative SOHS Characterization -/

section NoncommutativeSohs

private lemma fin_sum_split {d r : ℕ} (hr : r ≤ d) (f : Fin d → ℂ)
    (hf : ∀ a : Fin d, ¬ a.1 < r → f a = 0) :
    ∑ a : Fin d, f a = ∑ a : Fin r, f ⟨a.1, lt_of_lt_of_le a.2 hr⟩ := by
  have hsum := Fin.sum_congr' f (show r + (d - r) = d by omega)
  rw [← hsum, Fin.sum_univ_add]
  have hhi : ∑ a : Fin (d - r), f ((Fin.natAdd r a).cast (by omega)) = 0 :=
    Finset.sum_eq_zero fun a _ ↦ hf _ (by simp [Fin.natAdd])
  rw [hhi, add_zero]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  congr 1

private lemma mem_baseCone_of_levelOne_lift {X : Type*} [AddCommGroup X] [Module ℝ X]
    {C : PointedCone ℝ X} (hC : C.IsProperCone)
    {r : ℕ} {H : Submodule ℝ (HermitianMat r)} {π : H →ₗ[ℝ] X}
    (hcone1 : (minimalOpSys C hC).cone 1 =
      (((matrixOpSys r).cone 1).comap (matrixAmplify H.subtype 1)).map (matrixAmplify π 1))
    (x : X) :
    x ∈ C ↔ ∃ h : H, (H.subtype h).val.PosSemidef ∧ π h = x := by
  rw [← baseCone_minimalOpSys C hC, MatrixOrder.mem_baseCone, hcone1, PointedCone.mem_map]
  constructor
  · rintro ⟨b, hb, hbx⟩
    refine ⟨levelOneEquiv H b, ?_, ?_⟩
    · rw [PointedCone.mem_comap] at hb
      have hb1 : matrixAmplify H.subtype 1 (levelOneEquiv H b ⊗ₜ[ℝ] HermitianMat.one 1) =
          matrixAmplify H.subtype 1 b := by
        rw [← levelOneEquiv_symm_apply, LinearEquiv.symm_apply_apply]
      have hmem : H.subtype (levelOneEquiv H b) ∈ (matrixOpSys r).baseCone := by
        rw [MatrixOrder.mem_baseCone, ← matrixAmplify_tmul, hb1]; exact hb
      rwa [baseCone_matrixOpSys r, Matrix.mem_psdCone] at hmem
    · have hamp : levelOneEquiv X (matrixAmplify π 1 b) = π (levelOneEquiv H b) := by
        clear hbx hb
        induction b using TensorProduct.inductionOn with
        | tmul _ _ => simp
        | add _ _ hx hy => simp [map_add, hx, hy]
      rw [← hamp, hbx, levelOneEquiv_tmul]
      simp
  · rintro ⟨h, hh, rfl⟩
    refine ⟨h ⊗ₜ[ℝ] HermitianMat.one 1, ?_, by simp⟩
    rw [PointedCone.mem_comap, matrixAmplify_tmul, ← MatrixOrder.mem_baseCone,
      baseCone_matrixOpSys r, Matrix.mem_psdCone]
    exact hh

private lemma hasHermitianSqrtLift {r : ℕ} {A : Matrix (Fin r) (Fin r) ℂ} (hA : A.PosSemidef) :
    (CFC.sqrt A).IsHermitian ∧ (CFC.sqrt A).PosSemidef ∧ CFC.sqrt A * CFC.sqrt A = A :=
  ⟨(CFC.sqrt_nonneg A).posSemidef.isHermitian, (CFC.sqrt_nonneg A).posSemidef,
    CFC.sqrt_mul_sqrt_self A (by exact hA.nonneg)⟩

private lemma isSemialgebraicMap_coord {σ τ : Type*} [Finite τ]
    {f : (σ → ℝ) → (τ → ℝ)} (hf : TauCeti.IsSemialgebraicMap f) (i : τ) :
    TauCeti.IsSemialgebraicMap (fun x (_ : Unit) ↦ f x i) := by
  let proj : (τ → ℝ) →ₗ[ℝ] (Unit → ℝ) :=
    { toFun := fun v _ ↦ v i
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact (RealAlgebraic.isSemialgebraicMap_linearMap proj).comp hf

private lemma hermitian_entry_in_complexSpan {r : ℕ} {α : Type*}
    (Q : α → HermitianMat r)
    (idxEquiv : Fin r × Fin r ≃ Fin (r ^ 2))
    (gen : Fin (r ^ 2) → α → ℝ)
    (hgen : ∀ (p : Fin r × Fin r) (c : α),
      gen (idxEquiv p) c =
        if p.1 ≤ p.2 then ((Q c).val p.1 p.2).re else ((Q c).val p.1 p.2).im)
    (W : Submodule ℂ (α → ℂ))
    (hW : ∀ j : Fin (r ^ 2), (fun c : α ↦ (gen j c : ℂ)) ∈ W)
    (i l : Fin r) :
    (fun c : α ↦ (Q c).val i l) ∈ W := by
  rcases lt_trichotomy i l with hil | rfl | hli
  · have hre : ∀ c, ((Q c).val i l).re = gen (idxEquiv (i, l)) c := fun c ↦ by
      rw [hgen (i, l) c]; simp [hil.le]
    have him : ∀ c, ((Q c).val i l).im = -gen (idxEquiv (l, i)) c := fun c ↦ by
      rw [hgen (l, i) c, ite_eq_right (not_le.mpr hil)]
      have hstar : star ((Q c).val l i) = (Q c).val i l := by
        simpa using congrFun (congrFun (Q c).2.star_eq i) l
      have him' := congrArg Complex.im hstar
      simp only [Complex.star_def, Complex.conj_im] at him'
      linarith
    have hfun : (fun c : α ↦ (Q c).val i l) =
        (fun c ↦ (gen (idxEquiv (i, l)) c : ℂ)) -
          Complex.I • (fun c ↦ (gen (idxEquiv (l, i)) c : ℂ)) := by
      ext c
      apply Complex.ext <;> simp [hre c, him c]
    rw [hfun]
    exact W.sub_mem (hW (idxEquiv (i, l))) (W.smul_mem Complex.I (hW (idxEquiv (l, i))))
  · have hfun : (fun c : α ↦ (Q c).val i i) =
        fun c ↦ (gen (idxEquiv (i, i)) c : ℂ) := by
      ext c
      have hre : ((Q c).val i i).re = gen (idxEquiv (i, i)) c := by
        rw [hgen (i, i) c]; simp
      have him : ((Q c).val i i).im = 0 := by
        have h := congrArg Complex.im (show star ((Q c).val i i) = (Q c).val i i by
          simpa using congrFun (congrFun (Q c).2.star_eq i) i)
        simp only [Complex.star_def, Complex.conj_im] at h; linarith
      exact Complex.ext hre (by simpa using him)
    rw [hfun]
    exact hW (idxEquiv (i, i))
  · have hre : ∀ c, ((Q c).val i l).re = gen (idxEquiv (l, i)) c := fun c ↦ by
      rw [hgen (l, i) c, ite_eq_left hli.le]
      have hstar : star ((Q c).val l i) = (Q c).val i l := by
        simpa using congrFun (congrFun (Q c).2.star_eq i) l
      simpa [Complex.star_def] using congrArg Complex.re hstar.symm
    have him : ∀ c, ((Q c).val i l).im = gen (idxEquiv (i, l)) c := fun c ↦ by
      rw [hgen (i, l) c, ite_eq_right (not_le.mpr hli)]
    have hfun : (fun c : α ↦ (Q c).val i l) =
        (fun c ↦ (gen (idxEquiv (l, i)) c : ℂ)) +
          Complex.I • (fun c ↦ (gen (idxEquiv (i, l)) c : ℂ)) := by
      ext c
      apply Complex.ext <;> simp [hre c, him c]
    rw [hfun]
    exact W.add_mem (hW (idxEquiv (l, i))) (W.smul_mem Complex.I (hW (idxEquiv (i, l))))

/-- **Noncommutative SOHS characterization (forward direction):**
If `minimalOpSys C hC` admits a `matrixOpSys d`-lift, then `X` is finite-dimensional and there
exists a complex subspace `W ⊆ (C → ℂ)` spanned by `m ≤ d ^ 2` real-valued semialgebraic
functions on `C` (extended globally as semialgebraic maps on `X`) such that every positive linear
map `φ : X →ₗ[ℝ] HermitianMat t` (`t : ℕ`) admits a finite sum-of-Hermitian-squares factorization
`φ(c) = ∑ k, P_k(c)^* P_k(c)` with `P_k ∈ Mat_{d, t}(W)`. -/
theorem exists_ncSohs_of_hasOpSysLift_minimalOpSys
    {X : Type*} [AddCommGroup X] [Module ℝ X]
    (C : PointedCone ℝ X) (hC : C.IsProperCone) {d : ℕ}
    (hlift : HasOpSysLift (minimalOpSys C hC) (matrixOpSys d)) :
    ∃ (_ : FiniteDimensional ℝ X),
      ∃ (W : Submodule ℂ (C → ℂ)) (m : ℕ) (_ : m ≤ d ^ 2)
        (gen : Fin m → X → ℝ),
        W = Submodule.span ℂ (Set.range fun j (c : C) ↦ (gen j c.1 : ℂ)) ∧
        FiniteDimensional ℂ W ∧ Module.finrank ℂ W ≤ d ^ 2 ∧
        (∀ (n : ℕ) (e : X ≃ₗ[ℝ] (Fin n → ℝ)) (j : Fin m),
          TauCeti.IsSemialgebraicMap (fun x (_ : Unit) ↦ gen j (e.symm x)) ∧
          TauCeti.IsSemialgebraicOn (fun x (_ : Unit) ↦ gen j (e.symm x)) (e '' (C : Set X))) ∧
        ∀ (t : ℕ) (φ : X →ₗ[ℝ] HermitianMat t),
          (∀ c ∈ C, (φ c).val.PosSemidef) →
          ∃ (K : ℕ) (P : Fin K → Matrix (Fin d) (Fin t) W),
            ∀ c : C, (φ c.1).val =
              ∑ k : Fin K,
                ((P k).map fun w ↦ w.1 c)ᴴ * ((P k).map fun w ↦ w.1 c) := by
  classical
  have hfinX : FiniteDimensional ℝ X := finiteDimensional_of_hasOpSysLift_matrixOpSys hlift
  obtain ⟨r, hr_le, hprop⟩ := exists_hasProperOpSysLift_matrixOpSys_le (minimalOpSys C hC) d hlift
  obtain ⟨H, π, ⟨hH_inj, hcones⟩, hprop_int⟩ := hprop
  let eX : X ≃ₗ[ℝ] (Fin (Module.finrank ℝ X) → ℝ) := (Module.finBasis ℝ X).equivFun
  let eH : H ≃ₗ[ℝ] (Fin (Module.finrank ℝ H) → ℝ) := (Module.finBasis ℝ H).equivFun
  let L : (Fin (Module.finrank ℝ H) → ℝ) →ₗ[ℝ] (Fin (Module.finrank ℝ X) → ℝ) :=
    eX.toLinearMap.comp (π.comp eH.symm.toLinearMap)
  let inclH : (Fin (Module.finrank ℝ H) → ℝ) →ₗ[ℝ] (Fin r × Fin r ⊕ Fin r × Fin r → ℝ) :=
    (complexMatToReal r).toLinearMap.comp
      ((selfAdjoint.submodule ℝ (Matrix (Fin r) (Fin r) ℂ)).subtype.comp
        (H.subtype.comp eH.symm.toLinearMap))
  let psdSet : Set (Fin r × Fin r ⊕ Fin r × Fin r → ℝ) :=
    complexMatToReal r '' {A : Matrix (Fin r) (Fin r) ℂ | A.PosSemidef}
  have hpsdSet : TauCeti.IsSemialgebraic psdSet := isSemialgebraic_posSemidef_complex r
  let S_coord : Set (Fin (Module.finrank ℝ H) → ℝ) := inclH ⁻¹' psdSet
  have hS_coord : TauCeti.IsSemialgebraic S_coord :=
    (isSemialgebraicMap_linearMap inclH).isSemialgebraic_preimage hpsdSet
  have hS_coord_iff : ∀ y : Fin (Module.finrank ℝ H) → ℝ,
      y ∈ S_coord ↔ (H.subtype (eH.symm y)).val.PosSemidef := fun y ↦ by
    change inclH y ∈ psdSet ↔ _
    simp only [psdSet, inclH, Set.mem_image, Set.mem_ofPred_eq, LinearMap.comp_apply,
      LinearEquiv.coe_coe, Submodule.coe_subtype]
    exact ⟨fun ⟨A, hA, hAe⟩ ↦
        (show A = (H.subtype (eH.symm y)).val from
          (complexMatToReal r).injective hAe) ▸ hA,
      fun h ↦ ⟨(H.subtype (eH.symm y)).val, h, rfl⟩⟩
  have hLS_eq : L '' S_coord = eX '' (C : Set X) := by
    ext v
    simp only [Set.mem_image, SetLike.mem_coe, L, LinearMap.comp_apply, LinearEquiv.coe_coe]
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨π (eH.symm y), ?_, rfl⟩
      exact (mem_baseCone_of_levelOne_lift hC (hcones 1) _).mpr
        ⟨eH.symm y, (hS_coord_iff y).mp hy, rfl⟩
    · rintro ⟨x, hxC, rfl⟩
      obtain ⟨h, hh, rfl⟩ := (mem_baseCone_of_levelOne_lift hC (hcones 1) x).mp hxC
      refine ⟨eH h, (hS_coord_iff (eH h)).mpr (by simpa using hh), ?_⟩
      simp
  obtain ⟨ι₀, hι₀_semi, hι₀_spec⟩ :=
    exists_rightInverse_linearMap_isSemialgebraicOn L hS_coord
  rw [hLS_eq] at hι₀_semi hι₀_spec
  have heC_sa : TauCeti.IsSemialgebraic (eX '' (C : Set X)) := hι₀_semi.isSemialgebraic
  let sqrtMap : (Fin r × Fin r ⊕ Fin r × Fin r → ℝ) → (Fin r × Fin r ⊕ Fin r × Fin r → ℝ) :=
    fun a ↦ complexMatToReal r (CFC.sqrt ((complexMatToReal r).symm a))
  let Qcoord : (Fin (Module.finrank ℝ X) → ℝ) → (Fin r × Fin r ⊕ Fin r × Fin r → ℝ) :=
    sqrtMap ∘ inclH ∘ ι₀
  have hQcoord_semi : TauCeti.IsSemialgebraicOn Qcoord (eX '' (C : Set X)) :=
    (isSemialgebraicOn_psdSqrt_complex r).comp
      (((isSemialgebraicMap_linearMap inclH).isSemialgebraicOn hS_coord).comp
        hι₀_semi fun x hx ↦ (hι₀_spec x hx).1)
      fun y hy ↦ (hι₀_spec y hy).1
  let Qglobal : (Fin (Module.finrank ℝ X) → ℝ) → (Fin r × Fin r ⊕ Fin r × Fin r → ℝ) :=
    fun v ↦ if v ∈ eX '' (C : Set X) then Qcoord v else 0
  have hQglobal_semi : TauCeti.IsSemialgebraicMap Qglobal := by
    rw [← TauCeti.isSemialgebraicOn_univ]
    refine (hQcoord_semi.mono (TauCeti.isSemialgebraic_univ.inter heC_sa) fun _ hx ↦ hx.2).glue
      (TauCeti.isSemialgebraicOn_const 0 (TauCeti.isSemialgebraic_univ.sdiff heC_sa))
      (fun v hv ↦ ite_eq_left hv.2)
      (fun v hv ↦ ite_eq_right hv.2)
  let secH : C → H := fun c ↦ eH.symm (ι₀ (eX c.1))
  have hsecH_psd : ∀ c : C, (H.subtype (secH c)).val.PosSemidef := fun c ↦
    (hS_coord_iff (ι₀ (eX c.1))).mp (hι₀_spec (eX c.1) ⟨c.1, c.2, rfl⟩).1
  have hsecH_pi : ∀ c : C, π (secH c) = c.1 := fun c ↦ by
    have hL := (hι₀_spec (eX c.1) ⟨c.1, c.2, rfl⟩).2
    exact eX.injective hL
  let Q : X → HermitianMat r := fun x ↦
    if hx : x ∈ C then
      ⟨CFC.sqrt (H.subtype (secH ⟨x, hx⟩)).val,
        selfAdjoint.mem_iff.mpr (Matrix.isHermitian_iff_isSelfAdjoint.mp
          (hasHermitianSqrtLift (hsecH_psd ⟨x, hx⟩)).1)⟩
    else 0
  let idxEquiv : Fin r × Fin r ≃ Fin (r ^ 2) := finProdFinEquiv.trans (finCongr (sq r).symm)
  let gen : Fin (r ^ 2) → X → ℝ := fun j x ↦
    let p := idxEquiv.symm j
    if p.1 ≤ p.2 then ((Q x).val p.1 p.2).re else ((Q x).val p.1 p.2).im
  let W : Submodule ℂ (C → ℂ) :=
    Submodule.span ℂ (Set.range fun j : Fin (r ^ 2) ↦ fun c : C ↦ (gen j c.1 : ℂ))
  have hm_le : r ^ 2 ≤ d ^ 2 := Nat.pow_le_pow_left hr_le 2
  have hfinW : FiniteDimensional ℂ W := Module.Finite.span_of_finite _ (Set.finite_range _)
  have hdimW : Module.finrank ℂ W ≤ d ^ 2 :=
    (finrank_range_le_card (R := ℂ) (fun j : Fin (r ^ 2) ↦ fun c : C ↦ (gen j c.1 : ℂ))).trans
      (by simpa [Fintype.card_fin] using hm_le)
  have hQ_mem_W : ∀ (i l : Fin r), (fun c : C ↦ (Q c.1).val i l) ∈ W := fun i l ↦
    hermitian_entry_in_complexSpan (fun c : C ↦ Q c.1) idxEquiv (fun j c ↦ gen j c.1)
      (fun p c ↦ by dsimp [gen]; simp) W
      (fun j ↦ Submodule.subset_span ⟨j, rfl⟩) i l
  refine ⟨hfinX, W, r ^ 2, hm_le, gen, rfl, hfinW, hdimW, fun n e j ↦ ?_, fun t φ hφ ↦ ?_⟩
  · let p := idxEquiv.symm j
    let k : Fin r × Fin r ⊕ Fin r × Fin r := if p.1 ≤ p.2 then Sum.inl p else Sum.inr p
    have hcoord_semi : TauCeti.IsSemialgebraicMap (fun v (_ : Unit) ↦ Qglobal v k) :=
      isSemialgebraicMap_coord hQglobal_semi k
    let eLin : (Fin n → ℝ) →ₗ[ℝ] (Fin (Module.finrank ℝ X) → ℝ) :=
      eX.toLinearMap.comp e.symm.toLinearMap
    have hcomp_eq : (fun x (_ : Unit) ↦ gen j (e.symm x)) =
        fun x (_ : Unit) ↦ Qglobal (eLin x) k := by
      ext x ⟨⟩
      dsimp only [gen, p]
      by_cases hxC : e.symm x ∈ C
      · have heX_in : eX (e.symm x) ∈ eX '' (C : Set X) := ⟨e.symm x, hxC, rfl⟩
        have hQval : (Q (e.symm x)).val =
            (complexMatToReal r).symm (Qglobal (eLin x)) := by
          simp only [Q, hxC, ↓reduceDIte, Qglobal, eLin, LinearMap.comp_apply, LinearEquiv.coe_coe,
            heX_in, Qcoord, Function.comp_apply, sqrtMap]
          change CFC.sqrt (H.subtype (secH ⟨e.symm x, hxC⟩)).val =
            (complexMatToReal r).symm
              ((complexMatToReal r) (CFC.sqrt ((complexMatToReal r).symm
                (inclH (ι₀ (eX (e.symm x)))))))
          rw [LinearEquiv.symm_apply_apply]
          congr 1
          exact ((complexMatToReal r).symm_apply_apply
            (H.subtype (secH ⟨e.symm x, hxC⟩)).val).symm
        rw [hQval, complexMatToReal_symm_apply]
        dsimp only [k, p]
        split_ifs <;> simp
      · simp [Q, hxC, Qglobal, eLin]
    have hglob : TauCeti.IsSemialgebraicMap (fun x (_ : Unit) ↦ gen j (e.symm x)) := by
      rw [hcomp_eq]
      exact hcoord_semi.comp (isSemialgebraicMap_linearMap eLin)
    have heC_dom : e '' (C : Set X) = eLin ⁻¹' (eX '' (C : Set X)) := by
      ext v
      simp only [Set.mem_image, SetLike.mem_coe, Set.mem_preimage, eLin, LinearMap.comp_apply,
        LinearEquiv.coe_coe]
      exact ⟨fun ⟨x, hx, hv⟩ ↦ ⟨x, hx, by simp [← hv]⟩,
        fun ⟨x, hx, hv⟩ ↦ ⟨x, hx, (e.symm_apply_eq.mp (eX.injective hv.symm)).symm⟩⟩
    have heC_sa' : TauCeti.IsSemialgebraic (e '' (C : Set X)) := by
      rw [heC_dom]
      exact (isSemialgebraicMap_linearMap eLin).isSemialgebraic_preimage heC_sa
    exact ⟨hglob, hglob.isSemialgebraicOn heC_sa'⟩
  · have hφ_cp : (minimalOpSys C hC).IsCompletelyPositive (matrixOpSys t) φ :=
      (isCompletelyPositive_minimalOpSys_iff C hC φ).mpr hφ
    have hφπ_cp : ((matrixOpSys r).comap H.subtype hH_inj hprop_int).IsCompletelyPositive
        (matrixOpSys t) (φ.comp π) := fun s a ha ↦ by
      rw [matrixAmplify_comp, LinearMap.comp_apply]
      apply hφ_cp s
      rw [hcones s, PointedCone.mem_map]
      exact ⟨a, PointedCone.mem_comap.mpr
        ((matrixOpSys r).mem_comap_cone H.subtype hH_inj hprop_int s a |>.mp ha), rfl⟩
    obtain ⟨ψ, hψ_cp, hψ_ext⟩ := (matrixOpSys r).exists_isCompletelyPositive_extension
      H.subtype hH_inj hprop_int (φ.comp π) hφπ_cp
    obtain ⟨K, V, hV⟩ := (exists_kraus_of_isCompletelyPositive_matrixOpSys ψ).mp hψ_cp
    let P : Fin K → Matrix (Fin d) (Fin t) W := fun k ↦ Matrix.of fun a b ↦
      if ha : a.1 < r then
        ⟨fun c : C ↦ ∑ l : Fin r, (Q c.1).val ⟨a.1, ha⟩ l * V k l b, by
          have heq : (fun c : C ↦ ∑ l : Fin r, (Q c.1).val ⟨a.1, ha⟩ l * V k l b) =
              ∑ l : Fin r, V k l b • (fun c : C ↦ (Q c.1).val ⟨a.1, ha⟩ l) := by
            ext c; simp [Finset.sum_apply, mul_comm]
          rw [heq]; exact W.sum_mem fun l _ ↦ W.smul_mem _ (hQ_mem_W ⟨a.1, ha⟩ l)⟩
      else 0
    refine ⟨K, P, fun c ↦ ?_⟩
    have hφc : φ c.1 = ψ (H.subtype (secH c)) := by
      have h1 := LinearMap.congr_fun hψ_ext (secH c)
      simpa [LinearMap.comp_apply, hsecH_pi c] using h1.symm
    have hQ_sq : (Q c.1).val * (Q c.1).val = (H.subtype (secH c)).val := by
      have hsq := (hasHermitianSqrtLift (hsecH_psd c)).2.2
      simpa [Q, c.2] using hsq
    have hQ_herm : (Q c.1).valᴴ = (Q c.1).val := (Q c.1).2
    rw [hφc, hV (H.subtype (secH c)), ← hQ_sq]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ext i j
    have hterm : ((V k)ᴴ * ((Q c.1).val * (Q c.1).val) * V k) i j =
        (((Q c.1).val * V k)ᴴ * ((Q c.1).val * V k)) i j := by
      rw [Matrix.conjTranspose_mul, hQ_herm]; simp [Matrix.mul_assoc]
    rw [hterm]
    have hrhs_term : ∀ a : Fin d,
        star ((P k a i).1 c) * (P k a j).1 c =
          if ha : a.1 < r then
            star (∑ l : Fin r, (Q c.1).val ⟨a.1, ha⟩ l * V k l i) *
              (∑ l : Fin r, (Q c.1).val ⟨a.1, ha⟩ l * V k l j)
          else 0 := fun a ↦ by
      by_cases ha : a.1 < r
      · dsimp only [P]; simp only [Matrix.of_apply, dite_eq_left ha]
      · dsimp only [P]; simp only [Matrix.of_apply, dite_eq_right ha]; simp
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply, hrhs_term]
    rw [fin_sum_split hr_le _ fun a ha ↦ dite_eq_right ha]
    exact Finset.sum_congr rfl fun a _ ↦ by
      simp only [dite_eq_left a.2, Fin.eta]

/-- Restriction of `exists_ncSohs_of_hasOpSysLift_minimalOpSys` to any subset `χ ⊆ C` (in
particular any generating set `χ(C)`). -/
theorem exists_ncSohs_on_gen_of_hasOpSysLift_minimalOpSys
    {X : Type*} [AddCommGroup X] [Module ℝ X]
    (C : PointedCone ℝ X) (hC : C.IsProperCone) {χ : Set X} (hχC : χ ⊆ (C : Set X))
    {d : ℕ} (hlift : HasOpSysLift (minimalOpSys C hC) (matrixOpSys d)) :
    ∃ (_ : FiniteDimensional ℝ X),
      ∃ (W : Submodule ℂ (χ → ℂ)) (m : ℕ) (_ : m ≤ d ^ 2)
        (gen : Fin m → X → ℝ),
        W = Submodule.span ℂ (Set.range fun j (c : χ) ↦ (gen j c.1 : ℂ)) ∧
        FiniteDimensional ℂ W ∧ Module.finrank ℂ W ≤ d ^ 2 ∧
        (∀ (n : ℕ) (e : X ≃ₗ[ℝ] (Fin n → ℝ)) (j : Fin m),
          TauCeti.IsSemialgebraicMap (fun x (_ : Unit) ↦ gen j (e.symm x)) ∧
          TauCeti.IsSemialgebraicOn (fun x (_ : Unit) ↦ gen j (e.symm x)) (e '' (C : Set X))) ∧
        ∀ (t : ℕ) (φ : X →ₗ[ℝ] HermitianMat t),
          (∀ c ∈ C, (φ c).val.PosSemidef) →
          ∃ (K : ℕ) (P : Fin K → Matrix (Fin d) (Fin t) W),
            ∀ c : χ, (φ c.1).val =
              ∑ k : Fin K,
                ((P k).map fun w ↦ w.1 c)ᴴ * ((P k).map fun w ↦ w.1 c) := by
  obtain ⟨hfinX, W₀, m, hm, gen, hW₀_eq, -, _, hsemi, hsohs⟩ :=
    exists_ncSohs_of_hasOpSysLift_minimalOpSys C hC hlift
  let restr : (C → ℂ) →ₗ[ℂ] (χ → ℂ) :=
    { toFun := fun f c ↦ f ⟨c.1, hχC c.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let W : Submodule ℂ (χ → ℂ) :=
    Submodule.span ℂ (Set.range fun j (c : χ) ↦ (gen j c.1 : ℂ))
  have hfinW : FiniteDimensional ℂ W := Module.Finite.span_of_finite _ (Set.finite_range _)
  have hdimW : Module.finrank ℂ W ≤ d ^ 2 :=
    (finrank_range_le_card (R := ℂ) (fun j : Fin m ↦ fun c : χ ↦ (gen j c.1 : ℂ))).trans
      (by simpa [Fintype.card_fin] using hm)
  have hmaps : ∀ f ∈ W₀, restr f ∈ W := fun f hf ↦ by
    rw [hW₀_eq] at hf
    induction hf using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨j, rfl⟩ := h
      exact Submodule.subset_span ⟨j, rfl⟩
    | zero => simp [W.zero_mem]
    | add _ _ _ _ hu hv => rw [map_add]; exact W.add_mem hu hv
    | smul a _ _ hu => rw [map_smul]; exact W.smul_mem a hu
  refine ⟨hfinX, W, m, hm, gen, rfl, hfinW, hdimW, hsemi, fun t φ hφ ↦ ?_⟩
  obtain ⟨K, P₀, hP₀⟩ := hsohs t φ hφ
  refine ⟨K, fun k ↦ (P₀ k).map fun w ↦ ⟨restr w.1, hmaps w.1 w.2⟩, fun c ↦ ?_⟩
  simp only [Matrix.map_map, restr, LinearMap.coe_mk, AddHom.coe_mk]
  exact hP₀ ⟨c.1, hχC c.2⟩

/-- **Noncommutative SOHS characterization (converse direction):**
If `W ⊆ (χ → ℂ)` is a complex subspace of dimension at most `d` over a generating set `χ` of a
proper cone `C` such that every `φ ∈ Pos(C, Psd_t(ℂ))` (`t ≥ 1`) admits a factorization
`φ(c) = ∑ k, P_k(c)^* P_k(c)` with `P_k ∈ Mat_{d, t}(W)`, then `C^min` admits a `P^d`-lift. -/
theorem hasOpSysLift_minimalOpSys_of_ncSohs
    {X : Type*} [AddCommGroup X] [Module ℝ X]
    (C : PointedCone ℝ X) (hC : C.IsProperCone) (χ : Set X) (hχ : PointedCone.hull ℝ χ = C)
    {d : ℕ} (W : Submodule ℂ (χ → ℂ)) [FiniteDimensional ℂ W]
    (hdim : Module.finrank ℂ W ≤ d)
    (hSOHS : ∀ (t : ℕ), 1 ≤ t → ∀ (φ : X →ₗ[ℝ] HermitianMat t),
      (∀ c ∈ C, (φ c).val.PosSemidef) →
      ∃ (K : ℕ) (P : Fin K → Matrix (Fin d) (Fin t) W),
        ∀ c : χ, (φ c.1).val =
          ∑ k : Fin K, ((P k).map fun w ↦ w.1 c)ᴴ * ((P k).map fun w ↦ w.1 c)) :
    HasOpSysLift (minimalOpSys C hC) (matrixOpSys d) := by
  classical
  let r := Module.finrank ℂ W
  let b := Module.finBasis ℂ W
  let fVec : χ → (Fin d → ℂ) := fun c l ↦
    if hl : l.1 < r then (b ⟨l.1, hl⟩).1 c else 0
  let α : X → HermitianMat d := fun c ↦
    if hc : c ∈ χ then
      ⟨Matrix.vecMulVec (star (fVec ⟨c, hc⟩)) (fVec ⟨c, hc⟩),
        selfAdjoint.mem_iff.mpr (Matrix.isHermitian_iff_isSelfAdjoint.mp
          (Matrix.posSemidef_vecMulVec_star_self (fVec ⟨c, hc⟩)).isHermitian)⟩
    else 0
  refine hasOpSysLift_minimalOpSys_of_target_finiteDimensional C hC χ hχ (matrixOpSys d) α
    (fun c hc ↦ ?_) (fun t φ hφ ↦ ?_)
  · rw [baseCone_matrixOpSys d, Matrix.mem_psdCone]
    simp only [α, hc, ↓reduceDIte]
    exact Matrix.posSemidef_vecMulVec_star_self _
  · rcases Nat.eq_zero_or_pos t with rfl | ht
    · have hzero : ∀ (s : ℕ) (a : HermitianMat d ⊗[ℝ] HermitianMat s),
          matrixAmplify (0 : HermitianMat d →ₗ[ℝ] HermitianMat 0) s a = 0 := fun s a ↦ by
        induction a using TensorProduct.inductionOn with
        | tmul _ _ => simp
        | add _ _ hx hy => simp [map_add, hx, hy]
      refine ⟨0, fun s a _ ↦ by
        rw [hzero s a]
        exact ((matrixOpSys 0).cone s).zero_mem, fun c _ ↦ Subsingleton.elim _ _⟩
    · obtain ⟨K, P, hP⟩ := hSOHS t ht φ hφ
      let V : Fin K × Fin d → Matrix (Fin d) (Fin t) ℂ := fun p ↦
        Matrix.of fun l j ↦
          if hl : l.1 < r then b.repr (P p.1 p.2 j) ⟨l.1, hl⟩ else 0
      let ψ : HermitianMat d →ₗ[ℝ] HermitianMat t :=
        ∑ p : Fin K × Fin d, Matrix.hermitianCongr (V p)
      have hψ_cp : (matrixOpSys d).IsCompletelyPositive (matrixOpSys t) ψ :=
        ((matrixOpSys d).cpCone (matrixOpSys t)).sum_mem fun p _ ↦ by
          simpa using kraus_isCompletelyPositive (fun _ : Fin 1 ↦ V p)
      refine ⟨ψ, hψ_cp, fun c hc ↦ Subtype.ext ?_⟩
      rw [hP ⟨c, hc⟩, LinearMap.coe_sum, Finset.sum_apply]
      have hval_sum : ∀ (S : Finset (Fin K × Fin d)) (g : Fin K × Fin d → HermitianMat t),
          (∑ p ∈ S, g p).val = ∑ p ∈ S, (g p).val :=
        fun S g ↦ map_sum (selfAdjoint (Matrix (Fin t) (Fin t) ℂ)).subtype g S
      rw [hval_sum]
      change _ = ∑ p : Fin K × Fin d, (V p)ᴴ * (α c).val * V p
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ext i j
      rw [Matrix.sum_apply]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply]
      have hP_repr : ∀ (m : Fin d) (s : Fin t),
          (P k m s).1 ⟨c, hc⟩ = ∑ l : Fin d, fVec ⟨c, hc⟩ l * V (k, m) l s := fun m s ↦ by
        have hsum := congrArg (fun w : W ↦ w.1 ⟨c, hc⟩) (b.sum_repr (P k m s))
        rw [Submodule.coe_sum, Finset.sum_apply] at hsum
        rw [← hsum]
        have hsplit := fin_sum_split hdim
          (fun l : Fin d ↦ fVec ⟨c, hc⟩ l * V (k, m) l s)
          (fun l hl ↦ by
            have hl' : ¬ l.1 < r := hl
            simp [fVec, hl'])
        rw [hsplit]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        have hl_lt : l.1 < r := l.2
        simp only [fVec, V, Matrix.of_apply, hl_lt, ↓reduceDIte, Submodule.coe_smul_of_tower,
          Pi.smul_apply, smul_eq_mul]
        rw [mul_comm]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [hP_repr m i, hP_repr m j, star_sum, Finset.sum_mul]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l₂ _ ↦ Finset.sum_congr rfl fun l₁ _ ↦ ?_
      simp only [α, hc, ↓reduceDIte, Matrix.vecMulVec_apply, Pi.star_apply, star_mul']
      ring

private def nonProperLiftGamma : (Fin 3 → ℝ) →ₗ[ℝ] HermitianMat 3 where
  toFun z := ⟨Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => (z 0 : ℂ) | 1, 2 => (z 2 : ℂ) | 2, 1 => (z 2 : ℂ) | 2, 2 => (z 1 : ℂ)
    | _, _ => 0, by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
  map_add' _ _ := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_smul' _ _ := by ext i j; fin_cases i <;> fin_cases j <;> simp

private def nonProperLiftPi : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ) where
  toFun z _ := z 0 + z 2
  map_add' _ _ := by ext; simp; ring
  map_smul' _ _ := by ext; simp; ring

private def blockVec3 {s : ℕ} (u₀ u₁ u₂ : Fin s → ℂ) (p : Fin (3 * s)) : ℂ :=
  match (finProdFinEquiv.symm p).1 with
  | 0 => u₀ (finProdFinEquiv.symm p).2
  | 1 => u₁ (finProdFinEquiv.symm p).2
  | 2 => u₂ (finProdFinEquiv.symm p).2

private lemma quadForm_kronecker_blockVec3 {s : ℕ} (A : HermitianMat 3) (M : HermitianMat s)
    (u₀ u₁ u₂ : Fin s → ℂ) :
    star (blockVec3 u₀ u₁ u₂) ⬝ᵥ
        ((hermitianTensorEquiv 3 s (A ⊗ₜ[ℝ] M)).val *ᵥ blockVec3 u₀ u₁ u₂) =
      ∑ i : Fin 3, ∑ j : Fin 3, A.val i j *
        (star (match i with | 0 => u₀ | 1 => u₁ | 2 => u₂) ⬝ᵥ
          (M.val *ᵥ match j with | 0 => u₀ | 1 => u₁ | 2 => u₂)) := by
  let U : Fin 3 → Fin s → ℂ := fun i ↦ match i with | 0 => u₀ | 1 => u₁ | 2 => u₂
  change star (blockVec3 u₀ u₁ u₂) ⬝ᵥ
      ((hermitianTensorEquiv 3 s (A ⊗ₜ[ℝ] M)).val *ᵥ blockVec3 u₀ u₁ u₂) =
    ∑ i : Fin 3, ∑ j : Fin 3, A.val i j * (star (U i) ⬝ᵥ (M.val *ᵥ U j))
  have hblk : ∀ (i : Fin 3) (a : Fin s),
      blockVec3 u₀ u₁ u₂ (finProdFinEquiv (i, a)) = U i a := fun i a ↦ by
    fin_cases i <;> simp [blockVec3, U]
  simp only [dotProduct, Matrix.mulVec]
  rw [← (finProdFinEquiv (m := 3) (n := s)).sum_comp, Fintype.sum_prod_type]
  have hinner : ∀ (i : Fin 3) (a : Fin s),
      (∑ q : Fin (3 * s),
        (hermitianTensorEquiv 3 s (A ⊗ₜ[ℝ] M)).val (finProdFinEquiv (i, a)) q *
          blockVec3 u₀ u₁ u₂ q) =
      ∑ j : Fin 3, A.val i j * ∑ b : Fin s, M.val a b * U j b := fun i a ↦ by
    rw [← (finProdFinEquiv (m := 3) (n := s)).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [hermitianTensorEquiv_tmul, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_apply_apply, Matrix.kroneckerMap_apply, hblk j b]
    ring
  simp_rw [Pi.star_apply, hblk, hinner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

private lemma dotProduct_hermitian_conj {s : ℕ} (M : HermitianMat s) (u v : Fin s → ℂ) :
    star u ⬝ᵥ (M.val *ᵥ v) = star (star v ⬝ᵥ (M.val *ᵥ u)) := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul', star_star,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hstar : star (M.val i j) = M.val j i := by
    simpa using congrFun (congrFun M.2.star_eq j) i
  rw [hstar]; ring

private lemma nonProperLift_cones (s : ℕ) :
    (minimalOpSys (nonnegOrthantCone 1) (isProperCone_nonnegOrthant 1)).cone s =
      (((matrixOpSys 3).cone s).comap (matrixAmplify nonProperLiftGamma s)).map
        (matrixAmplify nonProperLiftPi s) := by
  let compZ : Fin 3 → ((Fin 3 → ℝ) ⊗[ℝ] HermitianMat s) →ₗ[ℝ] HermitianMat s := fun i ↦
    (TensorProduct.lid ℝ (HermitianMat s)).toLinearMap.comp
      (LinearMap.rTensor (HermitianMat s) (LinearMap.proj i))
  have hdecomp : ∀ B : (Fin 3 → ℝ) ⊗[ℝ] HermitianMat s,
      B = Pi.single 0 (1 : ℝ) ⊗ₜ[ℝ] compZ 0 B +
          Pi.single 1 (1 : ℝ) ⊗ₜ[ℝ] compZ 1 B +
          Pi.single 2 (1 : ℝ) ⊗ₜ[ℝ] compZ 2 B := fun B ↦ by
    induction B using TensorProduct.inductionOn with
    | tmul z M =>
      simp only [compZ, LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearMap.proj_apply,
        LinearEquiv.coe_coe, TensorProduct.lid_tmul, ← TensorProduct.smul_tmul,
        ← TensorProduct.add_tmul]
      congr 1
      ext i; fin_cases i <;> simp
    | add _ _ hx hy =>
      simp only [map_add, TensorProduct.tmul_add]
      conv_lhs => rw [hx, hy]
      abel
  let compX : ((Fin 1 → ℝ) ⊗[ℝ] HermitianMat s) →ₗ[ℝ] HermitianMat s :=
    (TensorProduct.lid ℝ (HermitianMat s)).toLinearMap.comp
      (LinearMap.rTensor (HermitianMat s) (LinearMap.proj 0))
  have hdecompX : ∀ a : (Fin 1 → ℝ) ⊗[ℝ] HermitianMat s,
      a = (fun _ : Fin 1 ↦ (1 : ℝ)) ⊗ₜ[ℝ] compX a := fun a ↦ by
    induction a using TensorProduct.inductionOn with
    | tmul x M =>
      simp only [compX, LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearMap.proj_apply,
        LinearEquiv.coe_coe, TensorProduct.lid_tmul, ← TensorProduct.smul_tmul]
      congr 1; ext i; fin_cases i; simp
    | add _ _ hx hy =>
      simp only [map_add, TensorProduct.tmul_add]
      conv_lhs => rw [hx, hy]
  have hquad_B : ∀ (B : (Fin 3 → ℝ) ⊗[ℝ] HermitianMat s) (u₀ u₁ u₂ : Fin s → ℂ),
      star (blockVec3 u₀ u₁ u₂) ⬝ᵥ ((hermitianTensorEquiv 3 s
          (matrixAmplify nonProperLiftGamma s B)).val *ᵥ blockVec3 u₀ u₁ u₂) =
        (star u₀ ⬝ᵥ ((compZ 0 B).val *ᵥ u₀)) +
        (star u₂ ⬝ᵥ ((compZ 1 B).val *ᵥ u₂)) +
        (star u₁ ⬝ᵥ ((compZ 2 B).val *ᵥ u₂)) +
        (star u₂ ⬝ᵥ ((compZ 2 B).val *ᵥ u₁)) := fun B u₀ u₁ u₂ ↦ by
    conv_lhs => rw [hdecomp B]
    simp only [map_add, matrixAmplify_tmul, AddSubgroup.coe_add, Matrix.add_mulVec,
      dotProduct_add]
    rw [quadForm_kronecker_blockVec3, quadForm_kronecker_blockVec3,
      quadForm_kronecker_blockVec3]
    simp [nonProperLiftGamma, Fin.sum_univ_three]
    ring
  ext a
  simp only [PointedCone.mem_map, PointedCone.mem_comap, mem_matrixOpSys_cone]
  constructor
  · intro ha
    let M := compX a
    have ha_eq : a = (fun _ : Fin 1 ↦ (1 : ℝ)) ⊗ₜ[ℝ] M := hdecompX a
    have hM_psd : M.val.PosSemidef := by
      rw [hermitianMat_posSemidef_iff_forall_pairing]
      intro P hP
      let ψP : (Fin 1 → ℝ) →ₗ[ℝ] HermitianMat s := (LinearMap.proj 0).smulRight P
      have hψP : ∀ c ∈ nonnegOrthantCone 1, (ψP c).val.PosSemidef := fun c hc ↦
        (Matrix.psdCone s).smul_mem (hc 0) hP
      have h0 := (mem_minimalOpSys_cone (isProperCone_nonnegOrthant 1)).mp ha ψP hψP
      rw [ha_eq, dualTensorEquiv_symm_tmul] at h0
      change 0 ≤ hermitianTransposePairing s (ψP (fun _ ↦ 1)) M at h0
      simpa [ψP, hermitianTransposePairing_symm P M] using h0
    refine ⟨Pi.single 0 (1 : ℝ) ⊗ₜ[ℝ] M, ?_, ?_⟩
    · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
          (hermitianTensorEquiv 3 s _).2 fun v ↦ ?_
      let u₀ : Fin s → ℂ := fun j ↦ v (finProdFinEquiv (0, j))
      let u₁ : Fin s → ℂ := fun j ↦ v (finProdFinEquiv (1, j))
      let u₂ : Fin s → ℂ := fun j ↦ v (finProdFinEquiv (2, j))
      have hv_eq : v = blockVec3 u₀ u₁ u₂ := by
        ext p
        obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective p
        simp only [blockVec3, u₀, u₁, u₂, Equiv.symm_apply_apply]
        fin_cases i <;> rfl
      rw [hv_eq, hquad_B]
      simp only [compZ, LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearMap.proj_apply,
        LinearEquiv.coe_coe, TensorProduct.lid_tmul, Pi.single_eq_same, one_smul,
        Pi.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0),
        Pi.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0), zero_smul, AddSubgroup.coe_zero,
        Matrix.zero_mulVec, dotProduct_zero, add_zero]
      exact hM_psd.dotProduct_mulVec_nonneg u₀
    · simp [matrixAmplify_tmul, nonProperLiftPi, ha_eq]
  · rintro ⟨B, hB, rfl⟩
    have hM0_psd : (compZ 0 B).val.PosSemidef :=
      Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (compZ 0 B).2 fun w ↦ by
        have h0 := hB.dotProduct_mulVec_nonneg (blockVec3 w 0 0)
        simpa [hquad_B] using h0
    have hM2_zero : compZ 2 B = 0 := by
      have hvec0 : ∀ u : Fin s → ℂ, (compZ 2 B).val *ᵥ u = 0 := fun u ↦ by
        let w := (compZ 2 B).val *ᵥ u
        let α : ℝ := (star w ⬝ᵥ ((compZ 2 B).val *ᵥ u)).re
        let β : ℝ := (star u ⬝ᵥ ((compZ 1 B).val *ᵥ u)).re
        have hα_nn : 0 ≤ α := by
          simp only [α, w, dotProduct, Pi.star_apply, Complex.re_sum, Complex.star_def,
            Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
          exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        have hquad_r : ∀ r : ℝ, 0 ≤ 2 * r * α + r ^ 2 * β := fun r ↦ by
          have h0 := hB.re_dotProduct_nonneg (blockVec3 0 w ((r : ℂ) • u))
          rw [RCLike.re_to_complex, hquad_B] at h0
          have hconj : (star w ⬝ᵥ ((compZ 2 B).val *ᵥ ((r : ℂ) • u)) +
              star ((r : ℂ) • u) ⬝ᵥ ((compZ 2 B).val *ᵥ w)).re = 2 * r * α := by
            rw [Matrix.mulVec_smul, dotProduct_smul, star_smul, smul_dotProduct,
              dotProduct_hermitian_conj (compZ 2 B) u w, Complex.add_re, Complex.star_def,
              Complex.conj_ofReal, smul_eq_mul, smul_eq_mul, Complex.re_ofReal_mul,
              Complex.re_ofReal_mul, Complex.conj_re]
            dsimp only [α]; ring
          have hβ : (star ((r : ℂ) • u) ⬝ᵥ ((compZ 1 B).val *ᵥ ((r : ℂ) • u))).re =
              r ^ 2 * β := by
            rw [Matrix.mulVec_smul, dotProduct_smul, star_smul, smul_dotProduct,
              Complex.star_def, Complex.conj_ofReal, smul_eq_mul, smul_eq_mul,
              Complex.re_ofReal_mul, Complex.re_ofReal_mul]
            dsimp only [β]; ring
          rw [star_zero, zero_dotProduct, zero_add, Complex.add_re, Complex.add_re, add_assoc,
            ← Complex.add_re, hconj, hβ] at h0
          linarith
        have hα_eq0 : α = 0 := by
          by_contra hα_ne
          have hα_pos : 0 < α := lt_of_le_of_ne hα_nn (Ne.symm hα_ne)
          let D : ℝ := |β| + 1
          have hD : 0 < D := by positivity
          have hneg := hquad_r (-α / D)
          have hbound : 2 * (-α / D) * α + (-α / D) ^ 2 * β < 0 := by
            have hle : β < D := (le_abs_self β).trans_lt (by simp [D])
            have hnum : 0 < α ^ 2 * (2 * D - β) := mul_pos (sq_pos_of_pos hα_pos) (by linarith)
            have hid : 2 * (-α / D) * α + (-α / D) ^ 2 * β =
                -(α ^ 2 * (2 * D - β)) / D ^ 2 := by
              field_simp [hD.ne']; ring
            rw [hid]
            exact div_neg_of_neg_of_pos (neg_neg_of_pos hnum) (sq_pos_of_pos hD)
          linarith
        have hsum0 : ∑ i : Fin s, ((w i).re ^ 2 + (w i).im ^ 2) = 0 := by
          have h1 : (star w ⬝ᵥ w).re = 0 := hα_eq0
          simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.star_def,
            Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re,
            ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq] at h1
          exact h1
        have hzero_comp : ∀ j : Fin s, w j = 0 := fun j ↦ by
          have hj := (Finset.sum_eq_zero_iff_of_nonneg
            (f := fun i : Fin s ↦ (w i).re ^ 2 + (w i).im ^ 2)
            fun _ _ ↦ by positivity).mp hsum0 j (Finset.mem_univ j)
          exact Complex.ext
            (by simp only [Complex.zero_re]; nlinarith [sq_nonneg (w j).re, sq_nonneg (w j).im])
            (by simp only [Complex.zero_im]; nlinarith [sq_nonneg (w j).re, sq_nonneg (w j).im])
        exact funext hzero_comp
      ext i j
      have hcol := congrFun (hvec0 (Pi.single j 1)) i
      simpa [Matrix.mulVec_single] using hcol
    have hπ0 : nonProperLiftPi (Pi.single 0 (1 : ℝ)) = fun _ ↦ (1 : ℝ) := by
      ext; simp [nonProperLiftPi]
    have hπ1 : nonProperLiftPi (Pi.single 1 (1 : ℝ)) = 0 := by
      ext; simp [nonProperLiftPi]
    have hπ_eq : matrixAmplify nonProperLiftPi s B =
        (fun _ : Fin 1 ↦ (1 : ℝ)) ⊗ₜ[ℝ] compZ 0 B := by
      conv_lhs => rw [hdecomp B]
      simp only [map_add, matrixAmplify_tmul, hπ0, hπ1, TensorProduct.zero_tmul, add_zero,
        hM2_zero, TensorProduct.tmul_zero]
    rw [hπ_eq, mem_minimalOpSys_cone]
    intro ψ hψ
    rw [dualTensorEquiv_symm_tmul]
    change 0 ≤ hermitianTransposePairing s (ψ (fun _ ↦ 1)) (compZ 0 B)
    rw [hermitianTransposePairing_symm]
    exact (hermitianMat_posSemidef_iff_forall_pairing _).mp hM0_psd _
      (hψ _ (fun _ ↦ zero_le_one))

private lemma nonProperLift_no_ext :
    let φ : (Fin 1 → ℝ) →ₗ[ℝ] HermitianMat 1 :=
      hermitianMatOneEquiv.symm.toLinearMap.comp (LinearMap.proj 0)
    ¬ ∃ ψ : HermitianMat 3 →ₗ[ℝ] HermitianMat 1,
      (matrixOpSys 3).IsCompletelyPositive (matrixOpSys 1) ψ ∧
        ∀ z, φ (nonProperLiftPi z) = ψ (nonProperLiftGamma z) := by
  intro φ
  rintro ⟨ψ, hψ_cp, hψ_eq⟩
  let E11 : HermitianMat 3 := ⟨Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then (1 : ℂ) else 0, by
    ext i j; fin_cases i <;> fin_cases j <;> simp⟩
  let E22 : HermitianMat 3 := ⟨Matrix.of fun i j ↦ if i = 2 ∧ j = 2 then (1 : ℂ) else 0, by
    ext i j; fin_cases i <;> fin_cases j <;> simp⟩
  let E1221 : HermitianMat 3 := ⟨Matrix.of fun i j ↦
    if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then (1 : ℂ) else 0, by
      ext i j; fin_cases i <;> fin_cases j <;> simp⟩
  have hE22_eq : nonProperLiftGamma ![0, 1, 0] = E22 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [nonProperLiftGamma, E22]
  have hE1221_eq : nonProperLiftGamma ![0, 0, 1] = E1221 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [nonProperLiftGamma, E1221]
  have hψ_E22 : ψ E22 = 0 := by
    rw [← hE22_eq, ← hψ_eq ![0, 1, 0]]
    have hpi : nonProperLiftPi ![0, 1, 0] = 0 := by ext; simp [nonProperLiftPi]
    simp [hpi]
  have hψ_E1221 : hermitianMatOneEquiv (ψ E1221) = 1 := by
    rw [← hE1221_eq, ← hψ_eq ![0, 0, 1]]
    have hpi : nonProperLiftPi ![0, 0, 1] 0 = 1 := by simp [nonProperLiftPi]
    simp [φ, hpi]
  let c := hermitianMatOneEquiv (ψ E11)
  let t : ℝ := -(2 * (|c| + 1))⁻¹
  let v : Fin 3 → ℂ := ![0, (t : ℂ), 1]
  let M : HermitianMat 3 := ⟨Matrix.vecMulVec v (star v),
    selfAdjoint.mem_iff.mpr (Matrix.isHermitian_iff_isSelfAdjoint.mp
      (Matrix.posSemidef_vecMulVec_self_star v).isHermitian)⟩
  have hv0 : v 0 = 0 := rfl
  have hv1 : v 1 = (t : ℂ) := rfl
  have hv2 : v 2 = 1 := rfl
  have hM_eq : M = t ^ 2 • E11 + t • E1221 + E22 := by
    ext i j
    dsimp only [M, E11, E1221, E22]
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.vecMulVec_apply, hv0, hv1, hv2, Complex.real_smul]
    ring
  have hM_psd : M ∈ (matrixOpSys 3).baseCone := by
    rw [baseCone_matrixOpSys 3, Matrix.mem_psdCone]
    exact Matrix.posSemidef_vecMulVec_self_star v
  have hψM_psd : ψ M ∈ (matrixOpSys 1).baseCone := hψ_cp.map_baseCone hM_psd
  rw [baseCone_matrixOpSys 1, Matrix.mem_psdCone] at hψM_psd
  have hnonneg : 0 ≤ hermitianMatOneEquiv (ψ M) :=
    (Complex.nonneg_iff.mp (hψM_psd.diag_nonneg (i := 0))).1
  rw [hM_eq] at hnonneg
  simp only [map_add, map_smul, smul_eq_mul] at hnonneg
  rw [hψ_E22, map_zero, add_zero, hψ_E1221, mul_one] at hnonneg
  have hden : 0 < 2 * (|c| + 1) := by positivity
  have hneg : t ^ 2 * c + t < 0 := by
    have hle : c < 2 * (|c| + 1) := by linarith [le_abs_self c, abs_nonneg c]
    have hpos_num : 0 < 2 * (|c| + 1) - c := sub_pos.mpr hle
    have hid : t ^ 2 * c + t = -(2 * (|c| + 1) - c) / (2 * (|c| + 1)) ^ 2 := by
      dsimp only [t]; field_simp [hden.ne']; ring
    rw [hid]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos hpos_num) (sq_pos_of_pos hden)
  linarith

/-- **Non-proper lift witness for `\label{thm:NC_lift_iff_SOHS}`**: the minimal operator system
over `nonnegOrthantCone 1` admits a (non-proper) `matrixOpSys 3`-lift `(π, γ)` for which the
positive map `φ(x) = x 0 • 1` admits neither a completely positive extension
`ψ : HermitianMat 3 →ₗ[ℝ] HermitianMat 1` along `γ` nor a Choi–Kraus representation
`∑ k, V_k^* γ(z) V_k` over `Z` without first applying facial reduction. -/
theorem nonProperLift_no_kraus_extension :
    ∃ (γ : (Fin 3 → ℝ) →ₗ[ℝ] HermitianMat 3) (π : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ))
      (φ : (Fin 1 → ℝ) →ₗ[ℝ] HermitianMat 1),
      IsOpSysLift (minimalOpSys (nonnegOrthantCone 1) (isProperCone_nonnegOrthant 1))
        (matrixOpSys 3) π γ ∧
      (∀ c ∈ nonnegOrthantCone 1, (φ c).val.PosSemidef) ∧
      (¬ ∃ ψ : HermitianMat 3 →ₗ[ℝ] HermitianMat 1,
        (matrixOpSys 3).IsCompletelyPositive (matrixOpSys 1) ψ ∧ ∀ z, φ (π z) = ψ (γ z)) ∧
      (¬ ∃ (K : ℕ) (V : Fin K → Matrix (Fin 3) (Fin 1) ℂ),
        ∀ z, (φ (π z)).val = ∑ k : Fin K, (V k)ᴴ * (γ z).val * V k) := by
  let φ : (Fin 1 → ℝ) →ₗ[ℝ] HermitianMat 1 :=
    hermitianMatOneEquiv.symm.toLinearMap.comp (LinearMap.proj 0)
  have hγ_inj : Function.Injective nonProperLiftGamma := fun z₁ z₂ heq ↦ by
    have hM := congrArg Subtype.val heq
    have h0 : z₁ 0 = z₂ 0 := by simpa [nonProperLiftGamma] using congrFun (congrFun hM 0) 0
    have h1 : z₁ 1 = z₂ 1 := by simpa [nonProperLiftGamma] using congrFun (congrFun hM 2) 2
    have h2 : z₁ 2 = z₂ 2 := by simpa [nonProperLiftGamma] using congrFun (congrFun hM 1) 2
    ext i; fin_cases i <;> assumption
  refine ⟨nonProperLiftGamma, nonProperLiftPi, φ, ⟨hγ_inj, nonProperLift_cones⟩,
    fun c hc ↦ ?_, nonProperLift_no_ext, ?_⟩
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (φ c).2 fun v ↦ ?_
    rw [show star v ⬝ᵥ ((φ c).val *ᵥ v) = ((c 0 : ℝ) : ℂ) * (star (v 0) * v 0) by
      simp [φ, dotProduct, Matrix.mulVec]; ring]
    exact mul_nonneg (by exact_mod_cast hc 0) (star_mul_self_nonneg (v 0))
  · rintro ⟨K, V, hV⟩
    refine nonProperLift_no_ext ⟨∑ k : Fin K, Matrix.hermitianCongr (V k),
      kraus_isCompletelyPositive V, fun z ↦ Subtype.ext ?_⟩
    have hval : (∑ k : Fin K, Matrix.hermitianCongr (V k) (nonProperLiftGamma z)).val =
        ∑ k : Fin K, (Matrix.hermitianCongr (V k) (nonProperLiftGamma z)).val :=
      map_sum (selfAdjoint (Matrix (Fin 1) (Fin 1) ℂ)).subtype _ Finset.univ
    rw [hV z, LinearMap.coe_sum, Finset.sum_apply, hval]
    rfl

end NoncommutativeSohs

end Papers.arxiv_2508_15348.OperatorSystem
