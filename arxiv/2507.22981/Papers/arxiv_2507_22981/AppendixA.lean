module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Keppeler, Malin Sjodahl, Bernanda
   Telalovic, "An $N$-independent tensor decomposition for SU($N$)", arXiv:2507.22981 (v1),
   https://arxiv.org/abs/2507.22981. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_22981.PairMultiplication
public import Papers.arxiv_2507_22981.BarredExamples
public import TauCeti.RepresentationTheory.ClassicalGroups.Determinant

/-!
# Appendix A: `GL(N)`, `SL(N)`, `U(N)`, and `SU(N)` Decompositions and Determinant Cancellation

This module proves the general-$N$ tensor product decomposition theorems for Algorithm 5 across
$\mathrm{GL}(N, \mathbb{C})$, $\mathrm{U}(N)$, $\mathrm{SL}(N, \mathbb{C})$, and $\mathrm{SU}(N)$,
together with the Appendix A determinant-factor cancellation analysis and the
Section 2 full-column determinant identity (`\label{sec:notation}`, eq. 2.1) of *An
$N$-independent tensor decomposition for $\mathrm{SU}(N)$* (`arXiv:2507.22981v1`) by Stefan
Keppeler, Malin Sjodahl, and Bernanda Telalovic under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2507_22981.nonempty_equiv_tprod_rationalWeylRep_pairPair`,
  `unitaryWeylChar_mul_eq_sum_pairPairMultiplicity`,
  `specialUnitaryWeylChar_mul_eq_sum_pairPairMultiplicity`: general-$N$ tensor product
  decompositions for multiplying two Young diagram pairs (Algorithm 5).
* `Papers.arxiv_2507_22981.pairPairMultiplicity_comm`, `pairPairMultiplicity_conj`,
  `pairPairMultiplicity_eq_zero_of_minRank_lt`: commutativity, conjugation symmetry, and
  rank-threshold vanishing of `pairPairMultiplicity`.
* `Papers.arxiv_2507_22981.nonempty_equiv_weylRepOfShape_rectangle_detPowerRep`,
  `nonempty_equiv_weylRepOfShape_barredDiagram`, `nonempty_equiv_weylRepOfShape_toYoungDiagram`,
  `nonempty_equiv_detCancel_pairPair_output`, `nonempty_equiv_detCancel_fixedPairDiagram`:
  Appendix A $\det$-power shift equivalences and full-column cancellation for
  $\mathrm{GL}(N, \mathbb{C})$ and $\mathrm{U}(N)$.
* `Papers.arxiv_2507_22981.nonempty_equiv_sl_tprod_rationalWeylRep_pairPair`,
  `nonempty_equiv_sl_tprod_weylRepOfShape_toYoungDiagram_pairPair`: restriction to
  $\mathrm{SL}(N, \mathbb{C})$, where determinant shifts on `toYoungDiagram` trivialize.
* `Papers.arxiv_2507_22981.nonempty_equiv_u_tprod_rationalWeylRep_pairPair`,
  `nonempty_equiv_su_tprod_rationalWeylRep_pairPair`: restriction of the `rationalWeylRep`
  decomposition to $\mathrm{U}(N)$ and $\mathrm{SU}(N)$.

## Source correspondence

* `main.tex` (`arXiv:2507.22981v1`):
  - Section 2, eq. (2.1): `weightOfShape_rectangle`,
    `nonempty_equiv_weylRepOfShape_rectangle_detPowerRep`, `fullColumns_add_eq_of_example_two_one`.
  - Section 6: `nonempty_equiv_tprod_rationalWeylRep_pairPair`,
    `unitaryWeylChar_mul_eq_sum_pairPairMultiplicity`,
    `specialUnitaryWeylChar_mul_eq_sum_pairPairMultiplicity`.
  - Appendix A: determinant-factor cancellation and $\mathrm{GL}(N)$,
    $\mathrm{SL}(N)$, $\mathrm{U}(N)$, $\mathrm{SU}(N)$ equivalence theorems.

## Formalization Notes

None in this module (uses the repaired `pairPairMultiplicity` from `PairMultiplication`).
-/

public section

namespace Papers.arxiv_2507_22981

open Finset MvPolynomial TauCeti

/-! ### `GL(N)`, `U(N)`, and `SU(N)` decompositions for pair-by-pair multiplication -/

/-- Local `AddCommGroup` instance on Weyl submodules. -/
private noncomputable local instance instAddCommGroupWeylSubmodulePair (N : ℕ) (d : YoungDiagram) :
    AddCommGroup (weylModuleOfShape ℂ N d).toSubmodule := inferInstance

private def equivCompHom {k H G V W : Type*} [CommRing k] [Monoid H] [Monoid G]
    [AddCommMonoid V] [AddCommMonoid W] [Module k V] [Module k W]
    {ρ : Representation k G V} {σ : Representation k G W} (f : H →* G)
    (e : Representation.Equiv ρ σ) :
    Representation.Equiv (ρ.comp f) (σ.comp f) :=
  Representation.Equiv.mk e.toLinearEquiv fun h ↦ e.isIntertwining' (f h)

private noncomputable def tprodCongr {k G V₁ V₂ W₁ W₂ : Type*} [CommRing k] [Monoid G]
    [AddCommMonoid V₁] [AddCommMonoid V₂] [AddCommMonoid W₁] [AddCommMonoid W₂]
    [Module k V₁] [Module k V₂] [Module k W₁] [Module k W₂]
    {ρ₁ : Representation k G V₁} {ρ₂ : Representation k G V₂}
    {σ₁ : Representation k G W₁} {σ₂ : Representation k G W₂}
    (e₁ : Representation.Equiv ρ₁ ρ₂) (e₂ : Representation.Equiv σ₁ σ₂) :
    Representation.Equiv (ρ₁.tprod σ₁) (ρ₂.tprod σ₂) :=
  Representation.Equiv.mk (TensorProduct.congr e₁.toLinearEquiv e₂.toLinearEquiv) fun g ↦ by
    ext v w
    exact congrArg₂ (· ⊗ₜ[k] ·)
      (LinearMap.congr_fun (e₁.isIntertwining' g) v)
      (LinearMap.congr_fun (e₂.isIntertwining' g) w)

private noncomputable def tprodCompEquiv {k H G V W : Type*} [CommRing k] [Monoid H] [Monoid G]
    [AddCommMonoid V] [AddCommMonoid W] [Module k V] [Module k W]
    (ρ : Representation k G V) (σ : Representation k G W) (f : H →* G) :
    Representation.Equiv ((ρ.tprod σ).comp f)
      (Representation.tprod (ρ.comp f) (σ.comp f)) :=
  Representation.Equiv.mk (LinearEquiv.refl k _) fun h ↦ by
    ext v w; simp [Representation.tprod_apply]

private noncomputable def directSumCompEquiv {k H G ι : Type*} [CommRing k] [Monoid H] [Monoid G]
    {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    (ρ : ∀ i, Representation k G (V i)) (f : H →* G) :
    Representation.Equiv ((Representation.directSum ρ).comp f)
      (Representation.directSum fun i ↦ (ρ i).comp f) :=
  Representation.Equiv.mk (LinearEquiv.refl k _) fun h ↦ LinearMap.ext fun x ↦
    DFinsupp.ext fun i ↦ by simp [Representation.directSum_apply]

private noncomputable def directSumCongr {k G ι : Type*} [CommRing k] [Monoid G]
    {V W : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]
    {ρ : ∀ i, Representation k G (V i)} {σ : ∀ i, Representation k G (W i)}
    (e : ∀ i, Representation.Equiv (ρ i) (σ i)) :
    Representation.Equiv (Representation.directSum ρ) (Representation.directSum σ) :=
  Representation.Equiv.mk
    { toFun := DFinsupp.mapRange.linearMap fun i ↦ (e i).toLinearMap
      invFun := DFinsupp.mapRange.linearMap fun i ↦ (e i).symm.toLinearMap
      left_inv := fun x ↦ by
        ext i; simp [(e i).symm_apply_apply]
      right_inv := fun x ↦ by
        ext i; simp [(e i).apply_symm_apply]
      map_add' := fun x y ↦ map_add _ x y
      map_smul' := fun c x ↦ map_smul _ c x }
    fun g ↦ LinearMap.ext fun x ↦ DFinsupp.ext fun i ↦ by
      change (e i) ((ρ i g) (x i)) = (σ i g) ((e i) (x i))
      exact LinearMap.congr_fun ((e i).isIntertwining' g) (x i)

private theorem char_rationalWeylRep_pairPair_diagGL {N : ℕ} {P R : YoungDiagramPair}
    (hP : P.minRank ≤ N) (hR : R.minRank ≤ N) (t : Fin N → ℂˣ) :
    (rationalWeylRep ℂ N (P.toDominantWeight N hP)).character (diagGL t) *
      (rationalWeylRep ℂ N (R.toDominantWeight N hR)).character (diagGL t) =
      ∑ Q ∈ (pairPairActiveSupport P R N).attach,
        (pairPairMultiplicity P R Q.1 N : ℂ) *
          (rationalWeylRep ℂ N
            (Q.1.toDominantWeight N (minRank_le_of_mem_pairPairActiveSupport Q.2))).character
            (diagGL t) := by
  classical
  set W₀ := P.barred.rowLen 0; set K_b := R.barred.rowLen 0; set Wb := W₀ + K_b
  set lam := P.toYoungDiagram N; set μ := R.toYoungDiagram N
  have hshiftP : (weightOfShape N lam).shift (-(W₀ : ℤ)) = P.toDominantWeight N hP := by
    ext i; simp only [lam, P.weightOfShape_toYoungDiagram hP, DominantWeight.shift_apply, W₀]; ring
  have hshiftR : (weightOfShape N μ).shift (-(K_b : ℤ)) = R.toDominantWeight N hR := by
    ext i; simp only [μ, R.weightOfShape_toYoungDiagram hR, DominantWeight.shift_apply, K_b]; ring
  rw [← hshiftP, ← hshiftR,
    char_rationalWeylRep_shift_weightOfShape_diagonal ℂ N (P.colLen_zero_toYoungDiagram_le N)
      (-(W₀ : ℤ)) t,
    char_rationalWeylRep_shift_weightOfShape_diagonal ℂ N (R.colLen_zero_toYoungDiagram_le N)
      (-(K_b : ℤ)) t]
  have hdet : (((∏ i, t i) ^ (-(W₀ : ℤ)) : ℂˣ) : ℂ) * (((∏ i, t i) ^ (-(K_b : ℤ)) : ℂˣ) : ℂ) =
      (((∏ i, t i) ^ (-(Wb : ℤ)) : ℂˣ) : ℂ) := by
    rw [← Units.val_mul, ← zpow_add]; congr 2; simp only [Wb]; push_cast; ring
  have hmul : ((((∏ i, t i) ^ (-(W₀ : ℤ)) : ℂˣ) : ℂ) *
        (MvPolynomial.eval fun i ↦ (t i : ℂ)) (diagramSchurPoly N ℂ lam)) *
      ((((∏ i, t i) ^ (-(K_b : ℤ)) : ℂˣ) : ℂ) *
        (MvPolynomial.eval fun i ↦ (t i : ℂ)) (diagramSchurPoly N ℂ μ)) =
      (((∏ i, t i) ^ (-(Wb : ℤ)) : ℂˣ) : ℂ) *
        (MvPolynomial.eval fun i ↦ (t i : ℂ))
          (diagramSchurPoly N ℂ lam * diagramSchurPoly N ℂ μ) := by
    rw [map_mul, ← hdet]; ring
  rw [hmul, diagramSchurPoly_mul_diagramSchurPoly_eq_sum_natCard_lrTableau,
    sum_nsmul_diagramSchurPoly_eq_sum_colLen_le, map_sum, Finset.mul_sum]
  set S := (Finset.univ : Finset {ν : (lam.card + μ.card).Partition //
    (YoungDiagram.ofPartition ν).colLen 0 ≤ N}).filter fun ν ↦
      0 < Nat.card (LRTableau lam (YoungDiagram.ofPartition ν.1) μ)
  have hdrop : (∑ ν : {ν : (lam.card + μ.card).Partition //
        (YoungDiagram.ofPartition ν).colLen 0 ≤ N},
      (((∏ i, t i) ^ (-(Wb : ℤ)) : ℂˣ) : ℂ) *
        (MvPolynomial.eval fun i ↦ (t i : ℂ))
          (Nat.card (LRTableau lam (YoungDiagram.ofPartition ν.1) μ) •
            diagramSchurPoly N ℂ (YoungDiagram.ofPartition ν.1))) =
      ∑ ν ∈ S, (((∏ i, t i) ^ (-(Wb : ℤ)) : ℂˣ) : ℂ) *
        ((Nat.card (LRTableau lam (YoungDiagram.ofPartition ν.1) μ) : ℂ) *
          (MvPolynomial.eval fun i ↦ (t i : ℂ))
            (diagramSchurPoly N ℂ (YoungDiagram.ofPartition ν.1))) := by
    rw [← Finset.sum_subset (s₁ := S) (Finset.filter_subset _ _)]
    · refine Finset.sum_congr rfl fun ν _ ↦ ?_; rw [map_nsmul, nsmul_eq_mul]
    · intro ν _ hnot; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
      simp [Nat.eq_zero_of_not_pos hnot]
  have hQ_lr : ∀ Q : {Q // Q ∈ pairPairActiveSupport P R N},
      Q.1.barred.rowLen 0 ≤ Wb ∧
        0 < Nat.card (LRTableau lam (fixedPairDiagram N Wb Q.1) μ) ∧
        (fixedPairDiagram N Wb Q.1).card = lam.card + μ.card := fun Q ↦ by
    have hQ := minRank_le_of_mem_pairPairActiveSupport Q.2
    have hpos := mem_pairPairActiveSupport.mp Q.2
    rw [pairPairMultiplicity_eq_natCard_lrTableau hP hR hQ] at hpos
    split_ifs at hpos with hW
    · obtain ⟨L⟩ := (Nat.card_pos_iff.mp hpos).1; exact ⟨hW, hpos, L.card_eq⟩
    · omega
  rw [hdrop]; symm
  refine Finset.sum_bij (fun Q _ ↦ ⟨(hQ_lr Q).2.2 ▸ shapePartition (fixedPairDiagram N Wb Q.1), by
      rw [ofPartition_eq_rec, ofPartition_shapePartition]
      exact colLen_zero_fixedPairDiagram_le N Wb Q.1⟩)
    (fun Q _ ↦ by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, ofPartition_eq_rec,
        ofPartition_shapePartition]; exact (hQ_lr Q).2.1)
    (fun Q₁ _ Q₂ _ heq ↦ by
      apply Subtype.ext; have h1 := congrArg (fun x ↦ YoungDiagram.ofPartition x.1) heq
      simp only [ofPartition_eq_rec, ofPartition_shapePartition] at h1
      rw [← recoverPair_fixedPairDiagram (minRank_le_of_mem_pairPairActiveSupport Q₁.2)
          (hQ_lr Q₁).1, h1,
        recoverPair_fixedPairDiagram (minRank_le_of_mem_pairPairActiveSupport Q₂.2) (hQ_lr Q₂).1])
    (fun ν hν ↦ ?_) (fun Q _ ↦ ?_)
  · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hν
    set d := YoungDiagram.ofPartition ν.1; set Q₀ := recoverPair N Wb d
    have hfix : fixedPairDiagram N Wb Q₀ = d := fixedPairDiagram_recoverPair ν.2
    have hmult : pairPairMultiplicity P R Q₀ N = Nat.card (LRTableau lam d μ) := by
      rw [pairPairMultiplicity_eq_natCard_lrTableau hP hR (minRank_recoverPair_le N Wb d),
        ite_eq_left_iff.mpr fun h ↦ absurd (rowLen_zero_barred_recoverPair_le N Wb d) h, hfix]
    refine ⟨⟨Q₀, mem_pairPairActiveSupport.mpr (hmult ▸ hν)⟩, Finset.mem_attach _ _, Subtype.ext ?_⟩
    apply YoungDiagram.ofPartition_injective
    simp only [ofPartition_eq_rec, ofPartition_shapePartition, hfix, d]
  · simp only [ofPartition_eq_rec, ofPartition_shapePartition]
    have hQ := minRank_le_of_mem_pairPairActiveSupport Q.2; have hW := (hQ_lr Q).1
    have hshiftQ : (weightOfShape N (fixedPairDiagram N Wb Q.1)).shift (-(Wb : ℤ)) =
        Q.1.toDominantWeight N hQ := by
      ext i; simp only [weightOfShape_fixedPairDiagram Q.1 hQ hW, DominantWeight.shift_apply]; ring
    rw [pairPairMultiplicity_eq_natCard_lrTableau hP hR hQ, ite_eq_left_iff.mpr fun h ↦ absurd hW h,
      ← hshiftQ, char_rationalWeylRep_shift_weightOfShape_diagonal ℂ N
        (colLen_zero_fixedPairDiagram_le N Wb Q.1) (-(Wb : ℤ)) t]; ring

/-- **$\mathrm{GL}(N, \mathbb{C})$ Decomposition for Pair-by-Pair Multiplication** (Algorithm 5). -/
theorem nonempty_equiv_tprod_rationalWeylRep_pairPair {N : ℕ} {P R : YoungDiagramPair}
    (hP : P.minRank ≤ N) (hR : R.minRank ≤ N) :
    Nonempty (Representation.Equiv
      ((rationalWeylRep ℂ N (P.toDominantWeight N hP)).tprod
        (rationalWeylRep ℂ N (R.toDominantWeight N hR)))
      (Representation.directSum fun x :
          Σ Q : {Q // Q ∈ pairPairActiveSupport P R N}, Fin (pairPairMultiplicity P R Q.1 N) ↦
        rationalWeylRep ℂ N
          (x.1.1.toDominantWeight N (minRank_le_of_mem_pairPairActiveSupport x.1.2)))) := by
  let a := (P.toDominantWeight N hP).detShiftShape
  let b := (R.toDominantWeight N hR).detShiftShape
  let _ : AddCommGroup (TensorProduct ℂ (weylModuleOfShape ℂ N a).toSubmodule
      (weylModuleOfShape ℂ N b).toSubmodule) :=
    TensorProduct.addCommGroup (R := ℂ) (M := (weylModuleOfShape ℂ N a).toSubmodule)
      (N := (weylModuleOfShape ℂ N b).toSubmodule)
  refine IsRationalRep.nonempty_equiv_of_forall_character_diagGL_eq
    ((isRationalRep_rationalWeylRep N _).tprod (isRationalRep_rationalWeylRep N _))
    (IsRationalRep.directSum fun _ ↦ isRationalRep_rationalWeylRep N _) fun t ↦ ?_
  refine (congrFun (Representation.char_tensor (V := (weylModuleOfShape ℂ N a).toSubmodule)
    (W := (weylModuleOfShape ℂ N b).toSubmodule) _ _) (diagGL t)).trans ?_
  rw [Pi.mul_apply, Representation.char_directSum, Fintype.sum_sigma,
    char_rationalWeylRep_pairPair_diagGL hP hR t, Finset.univ_eq_attach]
  refine Finset.sum_congr rfl fun Q _ ↦ ?_
  symm
  calc (∑ _ : Fin (pairPairMultiplicity P R Q.1 N),
        (rationalWeylRep ℂ N (Q.1.toDominantWeight N
          (minRank_le_of_mem_pairPairActiveSupport Q.2))).character (diagGL t))
      = (Finset.univ : Finset (Fin (pairPairMultiplicity P R Q.1 N))).card •
          (rationalWeylRep ℂ N (Q.1.toDominantWeight N
            (minRank_le_of_mem_pairPairActiveSupport Q.2))).character (diagGL t) := by
        rw [Finset.sum_const]
    _ = (pairPairMultiplicity P R Q.1 N : ℂ) *
          (rationalWeylRep ℂ N (Q.1.toDominantWeight N
            (minRank_le_of_mem_pairPairActiveSupport Q.2))).character (diagGL t) := by
        rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **$\mathrm{U}(N)$ Character Decomposition for Pair-by-Pair Multiplication** (Algorithm 5). -/
theorem unitaryWeylChar_mul_eq_sum_pairPairMultiplicity {N : ℕ} {P R : YoungDiagramPair}
    (hP : P.minRank ≤ N) (hR : R.minRank ≤ N) (U : Matrix.unitaryGroup (Fin N) ℂ) :
    unitaryWeylChar N (P.toDominantWeight N hP) U *
        unitaryWeylChar N (R.toDominantWeight N hR) U =
      ∑ Q ∈ (pairPairActiveSupport P R N).attach,
        (pairPairMultiplicity P R Q.1 N : ℂ) *
          unitaryWeylChar N
            (Q.1.toDominantWeight N (minRank_le_of_mem_pairPairActiveSupport Q.2)) U := by
  obtain ⟨z, hz⟩ := exists_isConj_unitaryTorusHom U
  have h1 := (isClassFunction_unitaryWeylChar N (P.toDominantWeight N hP)).apply_eq_of_isConj hz
  have h2 := (isClassFunction_unitaryWeylChar N (R.toDominantWeight N hR)).apply_eq_of_isConj hz
  have hrhs : (∑ Q ∈ (pairPairActiveSupport P R N).attach,
        (pairPairMultiplicity P R Q.1 N : ℂ) *
          unitaryWeylChar N
            (Q.1.toDominantWeight N (minRank_le_of_mem_pairPairActiveSupport Q.2)) U) =
      ∑ Q ∈ (pairPairActiveSupport P R N).attach,
        (pairPairMultiplicity P R Q.1 N : ℂ) *
          unitaryWeylChar N
            (Q.1.toDominantWeight N (minRank_le_of_mem_pairPairActiveSupport Q.2))
            (unitaryTorusHom (Fin N) z) :=
    Finset.sum_congr rfl fun _ _ ↦
      congrArg (_ * ·) ((isClassFunction_unitaryWeylChar N _).apply_eq_of_isConj hz)
  rw [h1, h2, hrhs]; simp only [unitaryWeylChar_apply, toUnits_unitaryTorusHom]
  exact char_rationalWeylRep_pairPair_diagGL hP hR fun j ↦ Circle.toUnits (z j)

/-- **$\mathrm{SU}(N)$ Character Decomposition for Pair-by-Pair Multiplication** (Algorithm 5). -/
theorem specialUnitaryWeylChar_mul_eq_sum_pairPairMultiplicity {N : ℕ} {P R : YoungDiagramPair}
    (hP : P.minRank ≤ N) (hR : R.minRank ≤ N) (V : Matrix.specialUnitaryGroup (Fin N) ℂ) :
    specialUnitaryWeylChar N (P.toDominantWeight N hP) V *
        specialUnitaryWeylChar N (R.toDominantWeight N hR) V =
      ∑ Q ∈ (pairPairActiveSupport P R N).attach,
        (pairPairMultiplicity P R Q.1 N : ℂ) *
          specialUnitaryWeylChar N
            (Q.1.toDominantWeight N (minRank_le_of_mem_pairPairActiveSupport Q.2)) V := by
  simp only [specialUnitaryWeylChar_eq_unitaryWeylChar]
  exact unitaryWeylChar_mul_eq_sum_pairPairMultiplicity hP hR _

/-! ### Rank vanishing, commutativity, and conjugation symmetry of `pairPairMultiplicity` -/

/-- Whenever $N < N_{\min}(P)$, $N < N_{\min}(R)$, or $N < N_{\min}(Q)$, the pair-by-pair
multiplicity `pairPairMultiplicity P R Q N` vanishes. -/
theorem pairPairMultiplicity_eq_zero_of_minRank_lt {P R Q : YoungDiagramPair} {N : ℕ}
    (h : N < P.minRank ∨ N < R.minRank ∨ N < Q.minRank) :
    pairPairMultiplicity P R Q N = 0 := by
  rw [pairPairMultiplicity_def]
  have : IsEmpty {T : PairPairTableau P R // T.minRank ≤ N ∧ T.finalPair = Q} :=
    ⟨fun ⟨T, hTN, hfin⟩ ↦ by
      rcases h with h1 | h2 | h3
      · exact absurd (T.init_minRank_le.trans hTN) (not_le_of_gt h1)
      · exact absurd (T.rhs_minRank_le.trans hTN) (not_le_of_gt h2)
      · exact absurd (hfin ▸ T.finalPair_minRank_le.trans hTN) (not_le_of_gt h3)⟩
  simp

private theorem integral_finset_sum_a {α ι E : Type*} [MeasurableSpace α]
    {μ : MeasureTheory.Measure α} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Finset ι} {f : ι → α → E}
    (hf : ∀ i ∈ s, MeasureTheory.Integrable (f i) μ) :
    ∫ a, ∑ i ∈ s, f i a ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hsum_int : ∀ t : Finset ι, (∀ j ∈ t, MeasureTheory.Integrable (f j) μ) →
        MeasureTheory.Integrable (fun a ↦ ∑ j ∈ t, f j a) μ := fun t ht ↦ by
      induction t using Finset.induction_on with
      | empty => simp
      | insert k u hku ihu =>
        simp only [Finset.sum_insert hku]
        exact (ht k (Finset.mem_insert_self k u)).add
          (ihu fun j hj ↦ ht j (Finset.mem_insert_of_mem hj))
    simp only [Finset.sum_insert hi]
    exact (MeasureTheory.integral_add (hf i (Finset.mem_insert_self i s))
      (hsum_int s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))).trans
      (by rw [ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)])

private theorem unitary_inner_pairPairSupport {N : ℕ} {P R Q : YoungDiagramPair}
    (hP : P.minRank ≤ N) (hR : R.minRank ≤ N) (hQ : Q.minRank ≤ N) :
    ∫ U : Matrix.unitaryGroup (Fin N) ℂ,
        unitaryWeylChar N (Q.toDominantWeight N hQ) U⁻¹ *
          (unitaryWeylChar N (P.toDominantWeight N hP) U *
            unitaryWeylChar N (R.toDominantWeight N hR) U)
        ∂haarProb (Matrix.unitaryGroup (Fin N) ℂ) =
      (pairPairMultiplicity P R Q N : ℂ) := by
  have hint : ∀ l m : DominantWeight N,
      MeasureTheory.Integrable (fun U : Matrix.unitaryGroup (Fin N) ℂ ↦
        unitaryWeylChar N l U⁻¹ * unitaryWeylChar N m U)
        (haarProb (Matrix.unitaryGroup (Fin N) ℂ)) := fun l m ↦
    integrable_continuousMap (Matrix.unitaryGroup (Fin N) ℂ)
      ⟨fun U ↦ unitaryWeylChar N l U⁻¹ * unitaryWeylChar N m U,
        ((unitaryWeylChar N l).continuous.comp continuous_inv).mul
          (unitaryWeylChar N m).continuous⟩
  have hfun : (fun U : Matrix.unitaryGroup (Fin N) ℂ ↦
      unitaryWeylChar N (Q.toDominantWeight N hQ) U⁻¹ *
        (unitaryWeylChar N (P.toDominantWeight N hP) U *
          unitaryWeylChar N (R.toDominantWeight N hR) U)) =
      fun U ↦ ∑ S ∈ (pairPairActiveSupport P R N).attach,
        (pairPairMultiplicity P R S.1 N : ℂ) *
          (unitaryWeylChar N (Q.toDominantWeight N hQ) U⁻¹ *
            unitaryWeylChar N
              (S.1.toDominantWeight N (minRank_le_of_mem_pairPairActiveSupport S.2)) U) := by
    ext U
    rw [unitaryWeylChar_mul_eq_sum_pairPairMultiplicity hP hR U, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_; ring
  rw [hfun, integral_finset_sum_a fun S _ ↦ (hint _ _).const_mul _]
  have hterm : ∀ S : {S // S ∈ pairPairActiveSupport P R N},
      (∫ U : Matrix.unitaryGroup (Fin N) ℂ,
        (pairPairMultiplicity P R S.1 N : ℂ) *
          (unitaryWeylChar N (Q.toDominantWeight N hQ) U⁻¹ *
            unitaryWeylChar N
              (S.1.toDominantWeight N (minRank_le_of_mem_pairPairActiveSupport S.2)) U)
        ∂haarProb (Matrix.unitaryGroup (Fin N) ℂ)) =
      if Q = S.1 then (pairPairMultiplicity P R S.1 N : ℂ) else 0 := fun S ↦ by
    rw [MeasureTheory.integral_const_mul, integral_haarProb_unitaryWeylChar_mul_inv]
    by_cases hQS : Q = S.1
    · simp [hQS]
    · have hne : Q.toDominantWeight N hQ ≠
          S.1.toDominantWeight N (minRank_le_of_mem_pairPairActiveSupport S.2) :=
        fun heq ↦ hQS (YoungDiagramPair.toDominantWeight_injective hQ _ heq)
      simp [hQS, hne]
  simp_rw [hterm]
  by_cases hmem : Q ∈ pairPairActiveSupport P R N
  · rw [Finset.sum_eq_single ⟨Q, hmem⟩]
    · simp
    · intro S _ hne
      have hQS : Q ≠ S.1 := fun h ↦ hne (Subtype.ext h.symm)
      simp [hQS]
    · intro hnot; exact absurd (Finset.mem_attach _ _) hnot
  · rw [Finset.sum_eq_zero]
    · have hzero : pairPairMultiplicity P R Q N = 0 := by
        by_contra hpos; exact hmem (mem_pairPairActiveSupport.mpr (Nat.pos_of_ne_zero hpos))
      simp [hzero]
    · intro S _
      have hQS : Q ≠ S.1 := fun h ↦ hmem (h ▸ S.2)
      simp [hQS]

/-- **Commutativity of Pair-by-Pair Multiplicities** ($P \otimes R \cong R \otimes P$):
for every rank $N$ and all pairs $P, R, Q$,
`pairPairMultiplicity P R Q N = pairPairMultiplicity R P Q N`. -/
theorem pairPairMultiplicity_comm (P R Q : YoungDiagramPair) (N : ℕ) :
    pairPairMultiplicity P R Q N = pairPairMultiplicity R P Q N := by
  by_cases hP : P.minRank ≤ N <;> by_cases hR : R.minRank ≤ N <;> by_cases hQ : Q.minRank ≤ N
  · have h1 := unitary_inner_pairPairSupport hP hR hQ
    have h2 := unitary_inner_pairPairSupport hR hP hQ
    have heq : (fun U : Matrix.unitaryGroup (Fin N) ℂ ↦
        unitaryWeylChar N (Q.toDominantWeight N hQ) U⁻¹ *
          (unitaryWeylChar N (P.toDominantWeight N hP) U *
            unitaryWeylChar N (R.toDominantWeight N hR) U)) =
        fun U ↦ unitaryWeylChar N (Q.toDominantWeight N hQ) U⁻¹ *
          (unitaryWeylChar N (R.toDominantWeight N hR) U *
            unitaryWeylChar N (P.toDominantWeight N hP) U) :=
      funext fun U ↦ by rw [mul_comm (unitaryWeylChar N (P.toDominantWeight N hP) U)]
    exact Nat.cast_injective (h1.symm.trans ((congrArg (∫ U, · U ∂_) heq).trans h2))
  all_goals
    rw [pairPairMultiplicity_eq_zero_of_minRank_lt (by omega),
      pairPairMultiplicity_eq_zero_of_minRank_lt (by omega)]

/-- **Conjugation symmetry for pair-by-pair multiplication**:
$\overline{P} \otimes \overline{R} \cong \overline{P \otimes R}$ for all ranks $N$ and pairs
$P, R, Q$. -/
theorem pairPairMultiplicity_conj (P R Q : YoungDiagramPair) (N : ℕ) :
    pairPairMultiplicity P R Q N = pairPairMultiplicity P.conj R.conj Q.conj N := by
  by_cases hP : P.minRank ≤ N <;> by_cases hR : R.minRank ≤ N <;> by_cases hQ : Q.minRank ≤ N
  · have hPc : P.conj.minRank ≤ N := by simpa using hP
    have hRc : R.conj.minRank ≤ N := by simpa using hR
    have hQc : Q.conj.minRank ≤ N := by simpa using hQ
    have h1 := congrArg (starRingEnd ℂ) (unitary_inner_pairPairSupport hP hR hQ)
    have h2 := unitary_inner_pairPairSupport hPc hRc hQc
    rw [map_natCast, ← integral_conj] at h1
    have heq : (fun U : Matrix.unitaryGroup (Fin N) ℂ ↦
        starRingEnd ℂ (unitaryWeylChar N (Q.toDominantWeight N hQ) U⁻¹ *
          (unitaryWeylChar N (P.toDominantWeight N hP) U *
            unitaryWeylChar N (R.toDominantWeight N hR) U))) =
        fun U ↦ unitaryWeylChar N (Q.conj.toDominantWeight N hQc) U⁻¹ *
          (unitaryWeylChar N (P.conj.toDominantWeight N hPc) U *
            unitaryWeylChar N (R.conj.toDominantWeight N hRc) U) := by
      ext U
      rw [← YoungDiagramPair.dual_toDominantWeight N Q hQ,
        ← YoungDiagramPair.dual_toDominantWeight N P hP,
        ← YoungDiagramPair.dual_toDominantWeight N R hR,
        unitaryWeylChar_dual, unitaryWeylChar_dual, unitaryWeylChar_dual, inv_inv]
      simp only [map_mul, ← unitaryWeylChar_inv, inv_inv]
    rw [heq] at h1
    exact Nat.cast_injective (h1.symm.trans h2)
  all_goals
    have hc : N < P.conj.minRank ∨ N < R.conj.minRank ∨ N < Q.conj.minRank := by
      simp only [YoungDiagramPair.minRank_conj]; omega
    rw [pairPairMultiplicity_eq_zero_of_minRank_lt (by omega),
      pairPairMultiplicity_eq_zero_of_minRank_lt hc]

/-! ### Appendix A (`app:GLN`) & Section 2 eq. (2.1): determinant twists and `SL(N)` restriction -/

/-- A rectangle of height `N` and width `c` has at most `N` rows. -/
theorem colLen_zero_rectangle_le (N c : ℕ) : (YoungDiagram.rectangle N c).colLen 0 ≤ N :=
  YoungDiagram.colLen_zero_rectangle_le N c

/-- The weight of `c` columns of length `N` is the trivial weight shifted by `(c : ℤ)`. -/
theorem weightOfShape_rectangle (N c : ℕ) :
    weightOfShape N (YoungDiagram.rectangle N c) = (weightOfShape N ⊥).shift (c : ℤ) := by
  ext i
  rw [weightOfShape_apply, YoungDiagram.rowLen_rectangle, ite_eq_left i.isLt,
    DominantWeight.shift_apply, weightOfShape_apply, YoungDiagram.rowLen_bot, Nat.cast_zero,
    zero_add]

/-- **Full-column determinant representation** (Section 2, eq. 2.1 & Appendix A):
a diagram consisting of `c` columns of length `N` (`YoungDiagram.rectangle N c`, and in
particular a single column `YoungDiagram.rectangle N 1`) carries the one-dimensional
determinant power representation `detPowerRep ℂ N (c : ℤ)` of `GL(N, ℂ)`. -/
theorem nonempty_equiv_weylRepOfShape_rectangle_detPowerRep (N c : ℕ) :
    Nonempty (Representation.Equiv
      (weylRepOfShape ℂ N (YoungDiagram.rectangle N c)) (detPowerRep ℂ N (c : ℤ))) := by
  refine IsRationalRep.nonempty_equiv_of_forall_character_diagGL_eq
    (isPolynomialRep_weylRepOfShape N _).isRationalRep (isRationalRep_detPowerRep (c : ℤ))
    fun t ↦ ?_
  rw [← char_rationalWeylRep_weightOfShape_diagonal ℂ N (colLen_zero_rectangle_le N c) t,
    weightOfShape_rectangle,
    char_rationalWeylRep_shift_diagonal ℂ N _ _ t,
    char_rationalWeylRep_weightOfShape_diagonal ℂ N (by simp) t,
    char_weylRepOfShape_diagonal_eq_eval_diagramSchurPoly,
    diagramSchurPoly_bot, map_one, mul_one, char_detPowerRep, det_diagGL]

/-- On `SL(N, ℂ)`, `YoungDiagram.rectangle N c` (in particular a column of length `N`) acts as
the trivial representation. -/
theorem nonempty_equiv_sl_weylRepOfShape_rectangle_trivial (N c : ℕ) :
    Nonempty (Representation.Equiv
      ((weylRepOfShape ℂ N (YoungDiagram.rectangle N c)).comp Matrix.SpecialLinearGroup.toGL)
      (Representation.trivial ℂ (Matrix.SpecialLinearGroup (Fin N) ℂ) ℂ)) := by
  obtain ⟨e⟩ := nonempty_equiv_weylRepOfShape_rectangle_detPowerRep N c
  refine ⟨(equivCompHom Matrix.SpecialLinearGroup.toGL e).trans ?_⟩
  rw [detPowerRep_comp_toGL]
  exact Representation.Equiv.refl _

/-- On `SU(N)`, the Weyl character of `YoungDiagram.rectangle N c` is identically `1`. -/
theorem specialUnitaryWeylChar_rectangle (N c : ℕ) (V : Matrix.specialUnitaryGroup (Fin N) ℂ) :
    specialUnitaryWeylChar N (weightOfShape N (YoungDiagram.rectangle N c)) V = 1 := by
  rw [weightOfShape_rectangle, specialUnitaryWeylChar_shift,
    specialUnitaryWeylChar_eq_unitaryWeylChar,
    unitaryWeylChar_eq_one_of_zero (funext fun _ ↦ by simp [weightOfShape_apply])]

/-- Concrete check of Section 2 eq. (2.1): adding one column of length `3` to `(3, 1)` yields
`(4, 2, 1)`, twisting the `GL(3, ℂ)` representation by `detPowerRep ℂ 3 1` while leaving the
`SL(3, ℂ)` representation and `SU(3)` Weyl character unchanged. -/
theorem fullColumns_add_eq_of_example_two_one :
    let d421 := ofPartList [4, 2, 1]
    let d31 := ofPartList [3, 1]
    weightOfShape 3 d421 = (weightOfShape 3 d31).shift 1 ∧
      Nonempty (Representation.Equiv (weylRepOfShape ℂ 3 d421)
        ((detPowerRep ℂ 3 1).tprod (weylRepOfShape ℂ 3 d31))) ∧
      Nonempty (Representation.Equiv
        ((weylRepOfShape ℂ 3 d421).comp Matrix.SpecialLinearGroup.toGL)
        ((weylRepOfShape ℂ 3 d31).comp Matrix.SpecialLinearGroup.toGL)) ∧
      specialUnitaryWeylChar 3 (weightOfShape 3 d421) =
        specialUnitaryWeylChar 3 (weightOfShape 3 d31) := by
  dsimp only
  set d421 := ofPartList [4, 2, 1]; set d31 := ofPartList [3, 1]
  have hw : weightOfShape 3 d421 = (weightOfShape 3 d31).shift 1 := by
    ext i; fin_cases i <;>
      simp [d421, d31, weightOfShape_apply, DominantWeight.shift_apply,
        rowLen_ofPartList (w := [4, 2, 1]) (by decide),
        rowLen_ofPartList (w := [3, 1]) (by decide)]
  have hc421 : d421.colLen 0 ≤ 3 := by
    rw [← YoungDiagram.length_rowLens, rowLens_ofPartList (w := [4, 2, 1]) (by decide)]; decide
  have hc31 : d31.colLen 0 ≤ 3 := by
    rw [← YoungDiagram.length_rowLens, rowLens_ofPartList (w := [3, 1]) (by decide)]; decide
  have hgl : Nonempty (Representation.Equiv (weylRepOfShape ℂ 3 d421)
      ((detPowerRep ℂ 3 1).tprod (weylRepOfShape ℂ 3 d31))) := by
    refine IsRationalRep.nonempty_equiv_of_forall_character_diagGL_eq
      (isPolynomialRep_weylRepOfShape 3 _).isRationalRep
      ((isRationalRep_detPowerRep 1).tprod (isPolynomialRep_weylRepOfShape 3 _).isRationalRep)
      fun t ↦ ?_
    rw [← char_rationalWeylRep_weightOfShape_diagonal ℂ 3 hc421 t, hw,
      char_rationalWeylRep_shift_diagonal ℂ 3 _ _ t,
      char_rationalWeylRep_weightOfShape_diagonal ℂ 3 hc31 t,
      congrFun (Representation.char_tensor _ _) (diagGL t), Pi.mul_apply,
      char_detPowerRep, det_diagGL]
  obtain ⟨egl⟩ := hgl
  refine ⟨hw, ⟨egl⟩, ⟨(equivCompHom Matrix.SpecialLinearGroup.toGL egl).trans
      (tprodDetPowerSLEquiv ℂ 3 1 (weylRepOfShape ℂ 3 d31))⟩, ?_⟩
  rw [hw, specialUnitaryWeylChar_shift]

/-- **Appendix A `GL(N)` determinant-twist for barred diagrams**:
replacing a barred diagram `ρ` (of width `ρ.rowLen 0`) by the fixed-$N$ ordinary diagram
`barredDiagram N ρ` twists the contragredient rational Weyl representation
`rationalWeylRep ℂ N (weightOfShape N ρ).dual` by `(det g)^{ρ.rowLen 0}`. -/
theorem nonempty_equiv_weylRepOfShape_barredDiagram {N : ℕ} (ρ : YoungDiagram) :
    Nonempty (Representation.Equiv (weylRepOfShape ℂ N (barredDiagram N ρ))
      ((detPowerRep ℂ N (ρ.rowLen 0 : ℤ)).tprod
        (rationalWeylRep ℂ N (weightOfShape N ρ).dual))) := by
  refine IsRationalRep.nonempty_equiv_of_forall_character_diagGL_eq
    (isPolynomialRep_weylRepOfShape N _).isRationalRep
    ((isRationalRep_detPowerRep _).tprod (isRationalRep_rationalWeylRep N _)) fun t ↦ ?_
  rw [← char_rationalWeylRep_weightOfShape_diagonal ℂ N (colLen_zero_barredDiagram_le N ρ) t,
    weightOfShape_barredDiagram N ρ, char_rationalWeylRep_shift_diagonal ℂ N _ _ t,
    congrFun (Representation.char_tensor _ _) (diagGL t), Pi.mul_apply,
    char_detPowerRep, det_diagGL]

/-- **Appendix A `U(N)` determinant-twist for barred diagrams**:
`unitaryWeylChar N (weightOfShape N (barredDiagram N ρ)) U =
  (U : Matrix (Fin N) (Fin N) ℂ).det ^ (ρ.rowLen 0 : ℤ) *
    unitaryWeylChar N (weightOfShape N ρ).dual U`. -/
theorem unitaryWeylChar_barredDiagram (N : ℕ) (ρ : YoungDiagram)
    (U : Matrix.unitaryGroup (Fin N) ℂ) :
    unitaryWeylChar N (weightOfShape N (barredDiagram N ρ)) U =
      (U : Matrix (Fin N) (Fin N) ℂ).det ^ (ρ.rowLen 0 : ℤ) *
        unitaryWeylChar N (weightOfShape N ρ).dual U := by
  rw [weightOfShape_barredDiagram N ρ, unitaryWeylChar_shift]

/-- **Appendix A `GL(N)` determinant-twist for Young diagram pairs**:
mapping a Young diagram pair `P` with `P.minRank ≤ N` to `P.toYoungDiagram N` twists the
composite rational Weyl representation `rationalWeylRep ℂ N (P.toDominantWeight N hP)` by
`(det g)^{P.barred.rowLen 0}`. -/
theorem nonempty_equiv_weylRepOfShape_toYoungDiagram {N : ℕ} (P : YoungDiagramPair)
    (hP : P.minRank ≤ N) :
    Nonempty (Representation.Equiv (weylRepOfShape ℂ N (P.toYoungDiagram N))
      ((detPowerRep ℂ N (P.barred.rowLen 0 : ℤ)).tprod
        (rationalWeylRep ℂ N (P.toDominantWeight N hP)))) := by
  refine IsRationalRep.nonempty_equiv_of_forall_character_diagGL_eq
    (isPolynomialRep_weylRepOfShape N _).isRationalRep
    ((isRationalRep_detPowerRep _).tprod (isRationalRep_rationalWeylRep N _)) fun t ↦ ?_
  rw [← char_rationalWeylRep_weightOfShape_diagonal ℂ N (P.colLen_zero_toYoungDiagram_le N) t,
    P.weightOfShape_toYoungDiagram hP, char_rationalWeylRep_shift_diagonal ℂ N _ _ t,
    congrFun (Representation.char_tensor _ _) (diagGL t), Pi.mul_apply,
    char_detPowerRep, det_diagGL]

/-- **Appendix A `U(N)` determinant-twist for Young diagram pairs**:
`unitaryWeylChar N (weightOfShape N (P.toYoungDiagram N)) U =
  (U : Matrix (Fin N) (Fin N) ℂ).det ^ (P.barred.rowLen 0 : ℤ) *
    unitaryWeylChar N (P.toDominantWeight N hP) U`. -/
theorem unitaryWeylChar_toYoungDiagram {N : ℕ} (P : YoungDiagramPair) (hP : P.minRank ≤ N)
    (U : Matrix.unitaryGroup (Fin N) ℂ) :
    unitaryWeylChar N (weightOfShape N (P.toYoungDiagram N)) U =
      (U : Matrix (Fin N) (Fin N) ℂ).det ^ (P.barred.rowLen 0 : ℤ) *
        unitaryWeylChar N (P.toDominantWeight N hP) U := by
  rw [P.weightOfShape_toYoungDiagram hP, unitaryWeylChar_shift]

/-- **Appendix A determinant-factor cancellation (`GL(N)`)**:
when mapping back from an $N$-dependent diagram `fixedPairDiagram N Wb Q` (left-block width
`Wb ≥ Q.barred.rowLen 0`, `Q.minRank ≤ N`) to `Q.toDominantWeight N hQ`, twisting by
`(det g)^{-Wb}` cancels both the `Q.barred.rowLen 0` barred columns and any remaining
`Wb - Q.barred.rowLen 0` columns of length `N`, recovering `rationalWeylRep ℂ N
(Q.toDominantWeight N hQ)`. -/
theorem nonempty_equiv_detCancel_pairPair_output {N Wb : ℕ} {Q : YoungDiagramPair}
    (hQ : Q.minRank ≤ N) (hW : Q.barred.rowLen 0 ≤ Wb) :
    Nonempty (Representation.Equiv
      ((detPowerRep ℂ N (-(Wb : ℤ))).tprod (weylRepOfShape ℂ N (fixedPairDiagram N Wb Q)))
      (rationalWeylRep ℂ N (Q.toDominantWeight N hQ))) := by
  refine IsRationalRep.nonempty_equiv_of_forall_character_diagGL_eq
    ((isRationalRep_detPowerRep _).tprod (isPolynomialRep_weylRepOfShape N _).isRationalRep)
    (isRationalRep_rationalWeylRep N _) fun t ↦ ?_
  have hshiftQ : (weightOfShape N (fixedPairDiagram N Wb Q)).shift (-(Wb : ℤ)) =
      Q.toDominantWeight N hQ := by
    ext i; simp only [weightOfShape_fixedPairDiagram Q hQ hW, DominantWeight.shift_apply]; ring
  rw [congrFun (Representation.char_tensor _ _) (diagGL t), Pi.mul_apply,
    char_detPowerRep, det_diagGL,
    ← char_rationalWeylRep_weightOfShape_diagonal ℂ N (colLen_zero_fixedPairDiagram_le N Wb Q) t,
    ← char_rationalWeylRep_shift_diagonal ℂ N _ (-(Wb : ℤ)) t, hshiftQ]

/-- `fixedPairDiagram N Wb Q` differs from `Q.toYoungDiagram N` on `GL(N, ℂ)` by exactly
`Wb - Q.barred.rowLen 0` full length-`N` columns, i.e.,
`detPowerRep ℂ N (Wb - Q.barred.rowLen 0)`. -/
theorem nonempty_equiv_detCancel_fixedPairDiagram {N Wb : ℕ} {Q : YoungDiagramPair}
    (hQ : Q.minRank ≤ N) (hW : Q.barred.rowLen 0 ≤ Wb) :
    Nonempty (Representation.Equiv (weylRepOfShape ℂ N (fixedPairDiagram N Wb Q))
      ((detPowerRep ℂ N ((Wb - Q.barred.rowLen 0 : ℕ) : ℤ)).tprod
        (weylRepOfShape ℂ N (Q.toYoungDiagram N)))) := by
  refine IsRationalRep.nonempty_equiv_of_forall_character_diagGL_eq
    (isPolynomialRep_weylRepOfShape N _).isRationalRep
    ((isRationalRep_detPowerRep _).tprod (isPolynomialRep_weylRepOfShape N _).isRationalRep)
    fun t ↦ ?_
  have hw : weightOfShape N (fixedPairDiagram N Wb Q) =
      (weightOfShape N (Q.toYoungDiagram N)).shift ((Wb - Q.barred.rowLen 0 : ℕ) : ℤ) := by
    ext i
    rw [weightOfShape_fixedPairDiagram Q hQ hW, Q.weightOfShape_toYoungDiagram hQ,
      DominantWeight.shift_apply, DominantWeight.shift_apply, DominantWeight.shift_apply,
      Nat.cast_sub hW]
    ring
  rw [← char_rationalWeylRep_weightOfShape_diagonal ℂ N (colLen_zero_fixedPairDiagram_le N Wb Q) t,
    hw, char_rationalWeylRep_shift_diagonal ℂ N _ _ t,
    char_rationalWeylRep_weightOfShape_diagonal ℂ N (Q.colLen_zero_toYoungDiagram_le N) t,
    congrFun (Representation.char_tensor _ _) (diagGL t), Pi.mul_apply,
    char_detPowerRep, det_diagGL]

/-- **$\mathrm{SL}(N, \mathbb{C})$ Decomposition for Pair-by-Ordinary Multiplication** (Alg. 3). -/
theorem nonempty_equiv_sl_tprod_rationalWeylRep_pairOrd {N : ℕ} {P : YoungDiagramPair}
    {μ : YoungDiagram} (hP : P.minRank ≤ N) (hμ : μ.colLen 0 ≤ N) :
    Nonempty (Representation.Equiv
      (((rationalWeylRep ℂ N (P.toDominantWeight N hP)).tprod
          (weylRepOfShape ℂ N μ)).comp Matrix.SpecialLinearGroup.toGL)
      (Representation.directSum fun x :
          Σ Q : {Q // Q ∈ pairOrdActiveSupport P μ N}, Fin (pairOrdMultiplicity P μ Q.1 N) ↦
        (rationalWeylRep ℂ N
          (x.1.1.toDominantWeight N (minRank_le_of_mem_pairOrdActiveSupport x.1.2))).comp
            Matrix.SpecialLinearGroup.toGL)) := by
  obtain ⟨e⟩ := nonempty_equiv_tprod_rationalWeylRep_pairOrd hP hμ
  exact ⟨(equivCompHom Matrix.SpecialLinearGroup.toGL e).trans (directSumCompEquiv _ _)⟩

/-- **$\mathrm{SL}(N, \mathbb{C})$ Decomposition for Pair-by-Barred Multiplication** (Alg. 4). -/
theorem nonempty_equiv_sl_tprod_rationalWeylRep_pairBar {N : ℕ} {P : YoungDiagramPair}
    {μ : YoungDiagram} (hP : P.minRank ≤ N) (hμ : μ.colLen 0 ≤ N) :
    Nonempty (Representation.Equiv
      (((rationalWeylRep ℂ N (P.toDominantWeight N hP)).tprod
          (rationalWeylRep ℂ N (weightOfShape N μ).dual)).comp Matrix.SpecialLinearGroup.toGL)
      (Representation.directSum fun x :
          Σ Q : {Q // Q ∈ pairBarActiveSupport P μ N}, Fin (pairBarMultiplicity P μ Q.1 N) ↦
        (rationalWeylRep ℂ N
          (x.1.1.toDominantWeight N (minRank_le_of_mem_pairBarActiveSupport x.1.2))).comp
            Matrix.SpecialLinearGroup.toGL)) := by
  obtain ⟨e⟩ := nonempty_equiv_tprod_rationalWeylRep_pairBar hP hμ
  exact ⟨(equivCompHom Matrix.SpecialLinearGroup.toGL e).trans (directSumCompEquiv _ _)⟩

/-- **$\mathrm{SL}(N, \mathbb{C})$ Decomposition for Pair-by-Pair Multiplication** (Alg. 5). -/
theorem nonempty_equiv_sl_tprod_rationalWeylRep_pairPair {N : ℕ} {P R : YoungDiagramPair}
    (hP : P.minRank ≤ N) (hR : R.minRank ≤ N) :
    Nonempty (Representation.Equiv
      (((rationalWeylRep ℂ N (P.toDominantWeight N hP)).tprod
          (rationalWeylRep ℂ N (R.toDominantWeight N hR))).comp Matrix.SpecialLinearGroup.toGL)
      (Representation.directSum fun x :
          Σ Q : {Q // Q ∈ pairPairActiveSupport P R N}, Fin (pairPairMultiplicity P R Q.1 N) ↦
        (rationalWeylRep ℂ N
          (x.1.1.toDominantWeight N (minRank_le_of_mem_pairPairActiveSupport x.1.2))).comp
            Matrix.SpecialLinearGroup.toGL)) := by
  obtain ⟨e⟩ := nonempty_equiv_tprod_rationalWeylRep_pairPair hP hR
  exact ⟨(equivCompHom Matrix.SpecialLinearGroup.toGL e).trans (directSumCompEquiv _ _)⟩

/-- **$\mathrm{SL}(N, \mathbb{C})$ Equivalence of Fixed-$N$ Ordinary and Rational Decompositions**:
for `SL(N, ℂ)`, all $\det$-shift powers between `weylRepOfShape ℂ N (P.toYoungDiagram N)` and
`rationalWeylRep ℂ N (P.toDominantWeight N hP)` trivialize, so the tensor product of fixed-$N$
diagram representations decomposes directly with multiplicities `pairPairMultiplicity P R Q N`. -/
theorem nonempty_equiv_sl_tprod_weylRepOfShape_toYoungDiagram_pairPair {N : ℕ}
    {P R : YoungDiagramPair} (hP : P.minRank ≤ N) (hR : R.minRank ≤ N) :
    Nonempty (Representation.Equiv
      (((weylRepOfShape ℂ N (P.toYoungDiagram N)).tprod
          (weylRepOfShape ℂ N (R.toYoungDiagram N))).comp Matrix.SpecialLinearGroup.toGL)
      (Representation.directSum fun x :
          Σ Q : {Q // Q ∈ pairPairActiveSupport P R N}, Fin (pairPairMultiplicity P R Q.1 N) ↦
        (weylRepOfShape ℂ N (x.1.1.toYoungDiagram N)).comp Matrix.SpecialLinearGroup.toGL)) := by
  obtain ⟨eP⟩ := nonempty_equiv_weylRepOfShape_toYoungDiagram P hP
  obtain ⟨eR⟩ := nonempty_equiv_weylRepOfShape_toYoungDiagram R hR
  obtain ⟨eMain⟩ := nonempty_equiv_sl_tprod_rationalWeylRep_pairPair hP hR
  have ePS : Representation.Equiv
      ((weylRepOfShape ℂ N (P.toYoungDiagram N)).comp Matrix.SpecialLinearGroup.toGL)
      ((rationalWeylRep ℂ N (P.toDominantWeight N hP)).comp Matrix.SpecialLinearGroup.toGL) :=
    (equivCompHom Matrix.SpecialLinearGroup.toGL eP).trans
      (tprodDetPowerSLEquiv ℂ N _ (rationalWeylRep ℂ N (P.toDominantWeight N hP)))
  have eRS : Representation.Equiv
      ((weylRepOfShape ℂ N (R.toYoungDiagram N)).comp Matrix.SpecialLinearGroup.toGL)
      ((rationalWeylRep ℂ N (R.toDominantWeight N hR)).comp Matrix.SpecialLinearGroup.toGL) :=
    (equivCompHom Matrix.SpecialLinearGroup.toGL eR).trans
      (tprodDetPowerSLEquiv ℂ N _ (rationalWeylRep ℂ N (R.toDominantWeight N hR)))
  have eQ : ∀ x :
      Σ Q : {Q // Q ∈ pairPairActiveSupport P R N}, Fin (pairPairMultiplicity P R Q.1 N),
      Representation.Equiv
        ((rationalWeylRep ℂ N
          (x.1.1.toDominantWeight N (minRank_le_of_mem_pairPairActiveSupport x.1.2))).comp
            Matrix.SpecialLinearGroup.toGL)
        ((weylRepOfShape ℂ N (x.1.1.toYoungDiagram N)).comp Matrix.SpecialLinearGroup.toGL) :=
    fun x ↦
      let hQx := minRank_le_of_mem_pairPairActiveSupport x.1.2
      let eQx := Classical.choice (nonempty_equiv_weylRepOfShape_toYoungDiagram x.1.1 hQx)
      ((equivCompHom Matrix.SpecialLinearGroup.toGL eQx).trans
        (tprodDetPowerSLEquiv ℂ N _ (rationalWeylRep ℂ N (x.1.1.toDominantWeight N hQx)))).symm
  refine ⟨(tprodCompEquiv _ _ _).trans
    ((tprodCongr ePS eRS).trans ((tprodCompEquiv _ _ _).symm.trans
      (eMain.trans (directSumCongr eQ))))⟩

/-- Canonical group homomorphism `SU(N) →* GL(N, ℂ)`. -/
def suToGLHom (N : ℕ) : Matrix.specialUnitaryGroup (Fin N) ℂ →* GL (Fin N) ℂ :=
  Unitary.toUnits.comp (suToUHom N)

/-- **$\mathrm{U}(N)$ Representation Decomposition for Pair-by-Pair Multiplication** (Alg. 5). -/
theorem nonempty_equiv_u_tprod_rationalWeylRep_pairPair {N : ℕ} {P R : YoungDiagramPair}
    (hP : P.minRank ≤ N) (hR : R.minRank ≤ N) :
    Nonempty (Representation.Equiv
      (((rationalWeylRep ℂ N (P.toDominantWeight N hP)).tprod
          (rationalWeylRep ℂ N (R.toDominantWeight N hR))).comp
            (Unitary.toUnits : Matrix.unitaryGroup (Fin N) ℂ →* GL (Fin N) ℂ))
      (Representation.directSum fun x :
          Σ Q : {Q // Q ∈ pairPairActiveSupport P R N}, Fin (pairPairMultiplicity P R Q.1 N) ↦
        (rationalWeylRep ℂ N
          (x.1.1.toDominantWeight N (minRank_le_of_mem_pairPairActiveSupport x.1.2))).comp
            (Unitary.toUnits : Matrix.unitaryGroup (Fin N) ℂ →* GL (Fin N) ℂ))) := by
  obtain ⟨e⟩ := nonempty_equiv_tprod_rationalWeylRep_pairPair hP hR
  exact ⟨(equivCompHom Unitary.toUnits e).trans (directSumCompEquiv _ _)⟩

/-- **$\mathrm{SU}(N)$ Representation Decomposition for Pair-by-Pair Multiplication** (Alg. 5). -/
theorem nonempty_equiv_su_tprod_rationalWeylRep_pairPair {N : ℕ} {P R : YoungDiagramPair}
    (hP : P.minRank ≤ N) (hR : R.minRank ≤ N) :
    Nonempty (Representation.Equiv
      (((rationalWeylRep ℂ N (P.toDominantWeight N hP)).tprod
          (rationalWeylRep ℂ N (R.toDominantWeight N hR))).comp (suToGLHom N))
      (Representation.directSum fun x :
          Σ Q : {Q // Q ∈ pairPairActiveSupport P R N}, Fin (pairPairMultiplicity P R Q.1 N) ↦
        (rationalWeylRep ℂ N
          (x.1.1.toDominantWeight N (minRank_le_of_mem_pairPairActiveSupport x.1.2))).comp
            (suToGLHom N))) := by
  obtain ⟨e⟩ := nonempty_equiv_tprod_rationalWeylRep_pairPair hP hR
  exact ⟨(equivCompHom (suToGLHom N) e).trans (directSumCompEquiv _ _)⟩

end Papers.arxiv_2507_22981
