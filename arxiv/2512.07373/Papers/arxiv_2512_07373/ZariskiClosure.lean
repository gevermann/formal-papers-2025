module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisenda Feliu, Joan Ferrer, Máté L.
   Telek, "Copositivity, discriminants and nonseparable signed supports", arXiv:2512.07373 (v3),
   https://arxiv.org/abs/2512.07373. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_07373.CriticalSystems

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.Algebra.GroupWithZero

/-!
# Zariski Closure of the Signed Discriminant

Comparison between the Zariski closure of the signed $(\mathcal{A}_+, \mathcal{A}_-)$-discriminant
$\nabla_{>0}(\mathcal{A}_+, \mathcal{A}_-)$ in $\mathbb{C}^{\mathcal{A}}$ and the image of the
classical Gel'fand–Kapranov–Zelevinsky $\mathcal{A}$-discriminant variety
$\nabla_{\mathbb{C}}(\mathcal{A})$ under the sign involution $\tau$, formalized under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2512_07373.castUnionSupportEquiv`,
  `Papers.arxiv_2512_07373.realToComplexCoeff`,
  `Papers.arxiv_2512_07373.complexCastUnionEquiv`.
- `Papers.arxiv_2512_07373.tauInvolution_complexADiscriminant_eq_zariskiClosure`.

## Source correspondence

Source: Elisenda Feliu, Joan Ferrer, Máté L. Telek, *Copositivity, discriminants and nonseparable
signed supports*, `arXiv:2512.07373v3` (`main.tex`, updated
2026-07-07).

- Proposition 2.6:
  `tauInvolution_complexADiscriminant_eq_zariskiClosure`.

## Formalization notes

None.
-/

public section

open Set Filter Topology Finset
open scoped BigOperators Pointwise Matrix

namespace Papers.arxiv_2512_07373

section ZariskiClosure

/-- Canonical bijection `↑(Apos ∪ Aneg) ≃ ↑(castSupport Apos ∪ castSupport Aneg)`. -/
noncomputable def castUnionSupportEquiv {n : ℕ} [DecidableEq (Fin n → ℤ)]
    [DecidableEq (Fin n → ℝ)] (Apos Aneg : Finset (Fin n → ℤ)) :
    ↑(Apos ∪ Aneg) ≃ ↑(castSupport Apos ∪ castSupport Aneg) :=
  Equiv.ofBijective
    (fun a ↦ ⟨castExp a.1, Finset.mem_union.mpr ((Finset.mem_union.mp a.2).imp
      mem_castSupport_castExp_iff.mpr mem_castSupport_castExp_iff.mpr)⟩)
    ⟨fun _ _ h ↦ Subtype.ext (castExp_injective n (Subtype.ext_iff.mp h)), fun y ↦ by
      rcases Finset.mem_union.mp y.2 with hy | hy
      · obtain ⟨a, ha, heq⟩ := mem_castSupport_iff.mp hy
        exact ⟨⟨a, Finset.mem_union_left _ ha⟩, Subtype.ext heq⟩
      · obtain ⟨a, ha, heq⟩ := mem_castSupport_iff.mp hy
        exact ⟨⟨a, Finset.mem_union_right _ ha⟩, Subtype.ext heq⟩⟩

@[simp]
theorem coe_castUnionSupportEquiv {n : ℕ} [DecidableEq (Fin n → ℤ)] [DecidableEq (Fin n → ℝ)]
    (Apos Aneg : Finset (Fin n → ℤ)) (a : ↑(Apos ∪ Aneg)) :
    (castUnionSupportEquiv Apos Aneg a : Fin n → ℝ) = castExp a.1 := by rfl

/-- Canonical real-to-complex embedding `ℝ^I → ℂ^I` of coefficient vectors. -/
def realToComplexCoeff {I : Type*} (c : I → ℝ) : I → ℂ := fun a ↦ (c a : ℂ)

theorem realToComplexCoeff_def {I : Type*} (c : I → ℝ) :
    realToComplexCoeff c = fun a ↦ (c a : ℂ) := by rfl

@[simp, grind =]
theorem realToComplexCoeff_apply {I : Type*} (c : I → ℝ) (a : I) :
    realToComplexCoeff c a = (c a : ℂ) := by rfl

/-- Complex coordinate-reindexing linear equivalence
$\mathbb{C}^{\mathcal{A}} \simeq_{\mathbb{C}} \mathbb{C}^{\mathrm{castSupport}(\mathcal{A})}$. -/
noncomputable def complexCastUnionEquiv {n : ℕ} [DecidableEq (Fin n → ℤ)]
    [DecidableEq (Fin n → ℝ)] (Apos Aneg : Finset (Fin n → ℤ)) :
    (↑(Apos ∪ Aneg) → ℂ) ≃ₗ[ℂ] (↑(castSupport Apos ∪ castSupport Aneg) → ℂ) :=
  LinearEquiv.piCongrLeft' ℂ (fun _ ↦ ℂ) (castUnionSupportEquiv Apos Aneg)

private lemma complexLaurentOfCoeff_sum {n : ℕ} (A : Finset (Fin n → ℤ)) (c : ↑A → ℂ)
    (g : (Fin n → ℤ) → ℂ → ℂ) (hg0 : ∀ a, g a 0 = 0)
    (hgadd : ∀ a r s, g a (r + s) = g a r + g a s) :
    (complexLaurentOfCoeff A c).coeff.sum g = ∑ a : ↑A, g a.1 (c a) := by
  classical
  rw [complexLaurentOfCoeff_def]
  have hcoe : (∑ a : ↑A, AddMonoidAlgebra.single a.1 (c a)).coeff =
      ∑ a : ↑A, Finsupp.single a.1 (c a) := by
    ext x; simp [AddMonoidAlgebra.coeff_sum]
  rw [hcoe]
  have hsum : ∀ (S : Finset ↑A), (∑ a ∈ S, Finsupp.single a.1 (c a)).sum g =
      ∑ a ∈ S, g a.1 (c a) := fun S ↦ by
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finsupp.sum_add_index' hg0 hgadd, Finsupp.sum_single_index (hg0 _),
        ih, Finset.sum_insert ha]
  exact hsum Finset.univ

private lemma complexMonomial_ne_zero {n : ℕ} (a : Fin n → ℤ) {z : Fin n → ℂ}
    (hz : z ∈ complexTorus n) : complexMonomial a z ≠ 0 := by
  rw [complexMonomial_def]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ zpow_ne_zero (a i) (mem_complexTorus_iff.mp hz i)

private lemma complexMonomial_ofReal {n : ℕ} (a : Fin n → ℤ) (x : Fin n → ℝ) :
    complexMonomial a (fun i ↦ (x i : ℂ)) = (Signomial.monomialRpow (castExp a) x : ℂ) := by
  rw [complexMonomial_def, castExp_def, monomialRpow_intCast, zpowMonomial_def,
    Complex.ofReal_prod]
  exact Finset.prod_congr rfl fun i _ ↦ (Complex.ofReal_zpow (x i) (a i)).symm

private lemma mem_complexSingSet_iff_sum {n : ℕ} {A : Finset (Fin n → ℤ)} {c : ↑A → ℂ}
    {z : Fin n → ℂ} (hz : z ∈ complexTorus n) :
    z ∈ complexSingSet (complexLaurentOfCoeff A c) ↔
      ∀ k : Fin (n + 1),
        ∑ a : ↑A, (Fin.cases (1 : ℂ) (fun i ↦ (a.1 i : ℂ)) k) *
          (c a * complexMonomial a.1 z) = 0 := by
  rw [mem_complexSingSet_iff, and_iff_right hz, evalComplexLaurent_def,
    complexLaurentOfCoeff_sum A c (fun a coeff ↦ coeff * complexMonomial a z)
      (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _),
    Fin.forall_fin_succ]
  simp only [Fin.cases_zero, one_mul, Fin.cases_succ]
  refine and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
  rw [complexToricGrad_def,
    complexLaurentOfCoeff_sum A c (fun a coeff ↦ coeff * (a i : ℂ) * complexMonomial a z)
      (fun _ ↦ by ring) (fun _ _ _ ↦ by ring)]
  have heq : (∑ a : ↑A, c a * (a.1 i : ℂ) * complexMonomial a.1 z) =
      ∑ a : ↑A, (a.1 i : ℂ) * (c a * complexMonomial a.1 z) :=
    Finset.sum_congr rfl fun a _ ↦ by ring
  rw [heq]

private lemma exists_affineBasis_of_isFullDim_castSupport {n : ℕ} {A : Finset (Fin n → ℤ)}
    (hfull : IsFullDim (castSupport A)) (hAne : A.Nonempty) :
    ∃ b : Fin (n + 1) → ↑A,
      Function.Injective b ∧
        IsUnit (Matrix.of (m := Fin (n + 1)) (n := Fin (n + 1)) (α := ℝ)
          fun k j ↦ Fin.cases (1 : ℝ) (fun i ↦ ((b j).1 i : ℝ)) k).det := by
  classical
  have hcast_ne : ((castSupport A : Finset (Fin n → ℝ)) : Set (Fin n → ℝ)).Nonempty := by
    obtain ⟨a₀, ha₀⟩ := hAne; exact ⟨castExp a₀, mem_castSupport_castExp_iff.mpr ha₀⟩
  obtain ⟨t, ht_sub, _, ht_indep, ht_ncard⟩ :=
    exists_affineIndependent_of_finiteDimensional ℝ (Fin n → ℝ)
      ((castSupport A : Finset (Fin n → ℝ)) : Set (Fin n → ℝ))
  have ht_fin : t.Finite := (Finset.finite_toSet (castSupport A)).subset ht_sub
  let : Fintype t := ht_fin.fintype
  have hspan_ne : affineSpan ℝ ((castSupport A : Finset (Fin n → ℝ)) : Set (Fin n → ℝ)) ≠ ⊥ := by
    rw [ne_eq, affineSpan_eq_bot]; exact hcast_ne.ne_empty
  have hfinDim : (affineSpan ℝ ((castSupport A : Finset (Fin n → ℝ)) : Set (Fin n → ℝ))).finDim =
      (n : WithBot ℕ) := by
    rw [AffineSubspace.finDim_eq_finrank hspan_ne,
      ← Convex.affineDim_eq_finrank_direction_affineSpan, ← supportDim_eq_affineDim_coe,
      isFullDim_iff.mp hfull]
  have hcard_t : Fintype.card t = n + 1 := by
    rw [hfinDim, Set.ncard_eq_toFinset_card t ht_fin, Set.Finite.card_toFinset] at ht_ncard
    exact ht_ncard
  let eFin : Fin (n + 1) ≃ t := (Fintype.equivFinOfCardEq hcard_t).symm
  let b : Fin (n + 1) → ↑A := fun j ↦
    ⟨(mem_castSupport_iff.mp (ht_sub (eFin j).2)).choose,
      (mem_castSupport_iff.mp (ht_sub (eFin j).2)).choose_spec.1⟩
  have hb_cast (j : Fin (n + 1)) : castExp (b j).1 = (eFin j).1 :=
    (mem_castSupport_iff.mp (ht_sub (eFin j).2)).choose_spec.2
  have hb_inj : Function.Injective b := fun j₁ j₂ h ↦
    eFin.injective (Subtype.ext (by rw [← hb_cast j₁, ← hb_cast j₂, h]))
  have hb_aff : AffineIndependent ℝ (fun j : Fin (n + 1) ↦ castExp (b j).1) := by
    have heq : (fun j : Fin (n + 1) ↦ castExp (b j).1) = (Subtype.val ∘ ⇑eFin.toEmbedding) :=
      funext hb_cast
    rw [heq]; exact ht_indep.comp_embedding eFin.toEmbedding
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.of fun k j ↦ Fin.cases (1 : ℝ) (fun i ↦ ((b j).1 i : ℝ)) k
  refine ⟨b, hb_inj, (Matrix.isUnit_iff_isUnit_det M).mp ?_⟩
  rw [← Matrix.mulVec_injective_iff_isUnit, Matrix.mulVec_injective_iff,
    Fintype.linearIndependent_iff]
  intro g hg
  have hsum0 : ∑ j : Fin (n + 1), g j = 0 := by
    simpa [M, Matrix.col, Finset.sum_apply, Function.swap] using congrFun hg 0
  have hlin := Fintype.linearIndependent_iff.mp
    ((affineIndependent_iff_linearIndependent_vsub ℝ (fun j ↦ castExp (b j).1) 0).mp hb_aff)
  have hsum_v : ∑ j : {x : Fin (n + 1) // x ≠ 0},
      g j.1 • (castExp (b j.1).1 -ᵥ castExp (b 0).1) = 0 := by
    ext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vsub_eq_sub, Pi.sub_apply,
      Pi.zero_apply, castExp_apply]
    have hi : ∑ j : Fin (n + 1), g j * ((b j).1 i : ℝ) = 0 := by
      simpa [M, Matrix.col, Finset.sum_apply, Function.swap] using congrFun hg i.succ
    have hsplit : ∑ j : {x : Fin (n + 1) // x ≠ 0}, g j.1 * (((b j.1).1 i : ℝ) - (b 0).1 i) =
        ∑ j : Fin (n + 1), g j * (((b j).1 i : ℝ) - (b 0).1 i) := by
      have h1 : (∑ j : {x : Fin (n + 1) // x ≠ 0}, g j.1 * (((b j.1).1 i : ℝ) - (b 0).1 i)) =
          ∑ x ∈ Finset.univ.erase (0 : Fin (n + 1)), g x * (((b x).1 i : ℝ) - (b 0).1 i) :=
        (Finset.sum_subtype (Finset.univ.erase (0 : Fin (n + 1))) (p := fun x ↦ x ≠ 0)
          (fun x ↦ by simp) (fun x ↦ g x * (((b x).1 i : ℝ) - (b 0).1 i))).symm
      rw [h1, Finset.sum_erase_eq_sub (Finset.mem_univ (0 : Fin (n + 1)))]; simp
    rw [hsplit]
    have hsub : ∑ j : Fin (n + 1), g j * (((b j).1 i : ℝ) - ((b 0).1 i : ℝ)) =
        (∑ j : Fin (n + 1), g j * ((b j).1 i : ℝ)) -
          (∑ j : Fin (n + 1), g j) * ((b 0).1 i : ℝ) := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsub, hi, hsum0, zero_mul, sub_zero]
  have hne0 : ∀ j : Fin (n + 1), j ≠ 0 → g j = 0 := fun j hj ↦ hlin (fun x ↦ g x.1) hsum_v ⟨j, hj⟩
  intro j
  by_cases hj : j = 0
  · subst hj
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (n + 1)))] at hsum0
    have hrest : ∑ x ∈ Finset.univ.erase (0 : Fin (n + 1)), g x = 0 :=
      Finset.sum_eq_zero fun x hx ↦ hne0 x (Finset.ne_of_mem_erase hx)
    linarith
  · exact hne0 j hj

/-- **Zariski closure of the signed discriminant**: for disjoint finite integer supports
$\mathcal{A}_+, \mathcal{A}_- \subseteq \mathbb{Z}^n$ whose union $\mathcal{A}$ is full
dimensional, if $\nabla_{>0}(\mathcal{A}_+, \mathcal{A}_-) \neq \varnothing$, then the image of
the classical $\mathcal{A}$-discriminant variety $\nabla_{\mathbb{C}}(\mathcal{A})$ under the
sign involution $\tau$ equals the Zariski closure of $\nabla_{>0}(\mathcal{A}_+, \mathcal{A}_-)$
in $\mathbb{C}^{\mathcal{A}}$. -/
theorem tauInvolution_complexADiscriminant_eq_zariskiClosure {n : ℕ}
    [DecidableEq (Fin n → ℤ)] [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℤ)} (hfull : IsFullDim (castSupport (Apos ∪ Aneg)))
    (hne : (signedDiscriminant (castSupport Apos) (castSupport Aneg)).Nonempty) :
    tauInvolution (castSupport Apos) (castSupport Aneg) ''
        (complexCastUnionEquiv Apos Aneg '' complexADiscriminant (Apos ∪ Aneg)) =
      MvPolynomial.zariskiClosure ℂ
        (realToComplexCoeff '' signedDiscriminant (castSupport Apos) (castSupport Aneg)) := by
  classical
  let A : Finset (Fin n → ℤ) := Apos ∪ Aneg
  let Ac : Finset (Fin n → ℝ) := castSupport Apos ∪ castSupport Aneg
  let eIdx : ↑A ≃ ↑Ac := castUnionSupportEquiv Apos Aneg
  let eLin : (↑A → ℂ) ≃ₗ[ℂ] (↑Ac → ℂ) := complexCastUnionEquiv Apos Aneg
  let τ : (↑Ac → ℂ) ≃ₗ[ℂ] (↑Ac → ℂ) :=
    { toFun := tauInvolution (castSupport Apos) (castSupport Aneg)
      invFun := tauInvolution (castSupport Apos) (castSupport Aneg)
      left_inv := tauInvolution_involutive _ _
      right_inv := tauInvolution_involutive _ _
      map_add' := fun _ _ ↦ funext fun _ ↦ by
        simp only [Pi.add_apply, tauInvolution_apply, add_mul]
      map_smul' := fun _ _ ↦ funext fun _ ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, tauInvolution_apply]; ring }
  let σA : ↑A → ℝ := fun a ↦ signVec (castSupport Apos) (castSupport Aneg) (eIdx a)
  have hσ_mul (a : ↑A) : σA a * σA a = 1 := signVec_mul_self _ _ (eIdx a)
  let φ : (↑A → ℂ) ≃ₗ[ℂ] (↑Ac → ℂ) := eLin.trans τ
  have hφ_symm_apply (u : ↑Ac → ℂ) (a : ↑A) : φ.symm u a = u (eIdx a) * (σA a : ℂ) := by
    change eLin.symm (tauInvolution (castSupport Apos) (castSupport Aneg) u) a = _
    rw [show eLin.symm (tauInvolution (castSupport Apos) (castSupport Aneg) u) a =
        tauInvolution (castSupport Apos) (castSupport Aneg) u (eIdx a) by
      simp [eLin, complexCastUnionEquiv, eIdx], tauInvolution_apply]
  let Sreal : Set (↑A → ℂ) :=
    φ.symm '' (realToComplexCoeff '' signedDiscriminant (castSupport Apos) (castSupport Aneg))
  let Scomp : Set (↑A → ℂ) := {c : ↑A → ℂ | (complexSingSet (complexLaurentOfCoeff A c)).Nonempty}
  have hgoal_iff :
      tauInvolution (castSupport Apos) (castSupport Aneg) '' (eLin '' complexADiscriminant A) =
        MvPolynomial.zariskiClosure ℂ
          (realToComplexCoeff '' signedDiscriminant (castSupport Apos) (castSupport Aneg)) ↔
      complexADiscriminant A = MvPolynomial.zariskiClosure ℂ Sreal := by
    have h1 : tauInvolution (castSupport Apos) (castSupport Aneg) ''
        (eLin '' complexADiscriminant A) = φ '' complexADiscriminant A := by
      rw [Set.image_image]; rfl
    have h2 : MvPolynomial.zariskiClosure ℂ
        (realToComplexCoeff '' signedDiscriminant (castSupport Apos) (castSupport Aneg)) =
        φ '' MvPolynomial.zariskiClosure ℂ Sreal := by
      rw [← MvPolynomial.zariskiClosure_image_linearEquiv φ Sreal]
      congr 1; change _ = φ '' (φ.symm '' _); rw [Set.image_image]; simp [φ.apply_symm_apply]
    rw [h1, h2]
    exact ⟨fun h ↦ (Set.image_eq_image φ.injective).mp h, fun h ↦ h ▸ rfl⟩
  rw [hgoal_iff]
  have hposSing_to_complex {c : ↑Ac → ℝ} {x : Fin n → ℝ}
      (hx : x ∈ posSingSet (signomialOfNonsigned (castSupport Apos) (castSupport Aneg) c)) :
      (fun i ↦ (x i : ℂ)) ∈
        complexSingSet (complexLaurentOfCoeff A (φ.symm (realToComplexCoeff c))) := by
    obtain ⟨hx_orth, _, _⟩ := mem_posSingSet_iff.mp hx
    have hz_torus : (fun i ↦ (x i : ℂ)) ∈ complexTorus n :=
      mem_complexTorus_iff.mpr fun i ↦ Complex.ofReal_ne_zero.mpr
        (Signomial.mem_posOrthant_iff.mp hx_orth i).ne'
    refine (mem_complexSingSet_iff_sum hz_torus).mpr fun k ↦ ?_
    have hcrit := (critSystem_eq_zero_iff hx_orth).mpr hx
    rw [critSystem_eq_critMatrix_mulVec] at hcrit
    have hk := congrFun hcrit k
    simp only [critMatrix_def, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at hk
    have hsum_cast :
        (∑ a : ↑A, Fin.cases (1 : ℂ) (fun i ↦ (a.1 i : ℂ)) k *
          (φ.symm (realToComplexCoeff c) a * complexMonomial a.1 (fun i ↦ (x i : ℂ)))) =
        ((∑ d : ↑Ac, Fin.cases (1 : ℝ) (fun i ↦ d.1 i) k *
          signVec (castSupport Apos) (castSupport Aneg) d *
          (c d * Signomial.monomialRpow d.1 x) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Fintype.sum_equiv eIdx _ _ fun a ↦ ?_
      rw [hφ_symm_apply, realToComplexCoeff_apply, complexMonomial_ofReal]
      have hcast : ∀ m : Fin (n + 1),
          ((Fin.cases (1 : ℝ) (fun i ↦ (eIdx a).1 i) m : ℝ) : ℂ) =
            Fin.cases (1 : ℂ) (fun i ↦ (a.1 i : ℂ)) m := fun m ↦
        Fin.cases (by simp) (fun i ↦ by
          change (((eIdx a).1 i : ℝ) : ℂ) = (a.1 i : ℂ)
          rw [show (eIdx a).1 = castExp a.1 from coe_castUnionSupportEquiv Apos Aneg a,
            castExp_apply]; simp) m
      rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_mul, hcast k,
        show (eIdx a).1 = castExp a.1 from coe_castUnionSupportEquiv Apos Aneg a]
      dsimp [σA]; ring
    rw [hsum_cast, hk, Complex.ofReal_zero]
  have hSreal_sub : Sreal ⊆ Scomp := by
    rintro _ ⟨_, ⟨c, hc, rfl⟩, rfl⟩
    obtain ⟨_, x, hx_sing⟩ := mem_signedDiscriminant_iff.mp hc
    exact ⟨fun i ↦ (x i : ℂ), hposSing_to_complex hx_sing⟩
  rw [complexADiscriminant_def]
  refine Set.Subset.antisymm ?_ ((MvPolynomial.zariskiClosure ℂ).monotone hSreal_sub)
  rw [MvPolynomial.zariskiClosure_apply Sreal, MvPolynomial.zariskiClosure_le_zeroLocus_iff]
  intro c' hc' P hP
  have hP_Sreal : ∀ y ∈ Sreal, MvPolynomial.aeval y P = 0 := hP
  obtain ⟨c₀, hc₀⟩ := hne
  obtain ⟨hc₀_pos, x₀, hx₀_sing⟩ := mem_signedDiscriminant_iff.mp hc₀
  obtain ⟨hx₀_orth, _, _⟩ := mem_posSingSet_iff.mp hx₀_sing
  by_cases hAne : A.Nonempty
  · obtain ⟨b, hb_inj, hM_unit⟩ := exists_affineBasis_of_isFullDim_castSupport hfull hAne
    let M_R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
      Matrix.of fun k j ↦ Fin.cases (1 : ℝ) (fun i ↦ ((b j).1 i : ℝ)) k
    let M_C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := M_R.map (algebraMap ℝ ℂ)
    have hM_C_unit : IsUnit M_C.det := by
      have hdet : M_C.det = (M_R.det : ℂ) := by
        simpa [M_C] using (RingHom.map_det (algebraMap ℝ ℂ) M_R).symm
      rw [hdet, isUnit_iff_ne_zero]
      exact Complex.ofReal_ne_zero.mpr (isUnit_iff_ne_zero.mp hM_unit)
    let I₀ : Finset ↑A := Finset.univ.image b
    let I₁ : Finset ↑A := Finset.univ \ I₀
    let bInv : ∀ a : ↑A, a ∈ I₀ → Fin (n + 1) := fun a ha ↦ (Finset.mem_image.mp ha).choose
    have hbInv_spec {a : ↑A} (ha : a ∈ I₀) : b (bInv a ha) = a :=
      (Finset.mem_image.mp ha).choose_spec.2
    let colR (d : ↑A) : Fin (n + 1) → ℝ := fun k ↦ Fin.cases (1 : ℝ) (fun i ↦ (d.1 i : ℝ)) k
    let colC (d : ↑A) : Fin (n + 1) → ℂ := fun k ↦ Fin.cases (1 : ℂ) (fun i ↦ (d.1 i : ℂ)) k
    let K_R (j : Fin (n + 1)) (d : ↑I₁) : ℝ := -((M_R⁻¹ *ᵥ colR d.1) j)
    let paramR (w : ↑I₁ → ℝ) (x : Fin n → ℝ) (a : ↑A) : ℝ :=
      if ha : a ∈ I₀ then ∑ d : ↑I₁, K_R (bInv a ha) d * w d * zpowMonomial (d.1.1 - a.1) x
      else w ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩⟩
    let paramC (w : ↑I₁ → ℂ) (z : Fin n → ℂ) (a : ↑A) : ℂ :=
      if ha : a ∈ I₀ then
        ∑ d : ↑I₁, (K_R (bInv a ha) d : ℂ) * w d * complexMonomial (d.1.1 - a.1) z
      else w ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩⟩
    have hparam_ofReal (w : ↑I₁ → ℝ) (x : Fin n → ℝ) (a : ↑A) :
        paramC (fun d ↦ (w d : ℂ)) (fun i ↦ (x i : ℂ)) a = (paramR w x a : ℂ) := by
      by_cases hI : a ∈ I₀
      · simp only [paramC, paramR, hI, ↓reduceDIte, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [complexMonomial_ofReal, castExp_def, monomialRpow_intCast]; simp
      · simp only [paramC, paramR, hI, ↓reduceDIte]
    have hM_mul_colR (d : ↑I₁) : M_R *ᵥ (fun j ↦ (M_R⁻¹ *ᵥ colR d.1) j) = colR d.1 := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M_R hM_unit, Matrix.one_mulVec]
    have hparamC_of_sing {u : ↑A → ℂ} {z : Fin n → ℂ} (hz : z ∈ complexTorus n)
        (hsing : z ∈ complexSingSet (complexLaurentOfCoeff A u)) :
        u = paramC (fun d : ↑I₁ ↦ u d.1) z := by
      have hsys := (mem_complexSingSet_iff_sum hz).mp hsing
      have hsplit_eq : M_C *ᵥ (fun j ↦ u (b j) * complexMonomial (b j).1 z) =
          -(∑ d : ↑I₁, (u d.1 * complexMonomial d.1.1 z) • colC d.1) := by
        ext k
        have hk := hsys k
        rw [← Finset.sum_sdiff (Finset.subset_univ I₀), add_comm] at hk
        have hI₀_sum : ∑ a ∈ I₀, colC a k * (u a * complexMonomial a.1 z) =
            (M_C *ᵥ fun j ↦ u (b j) * complexMonomial (b j).1 z) k := by
          rw [Finset.sum_image (fun x _ y _ h ↦ hb_inj h), Matrix.mulVec, dotProduct]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hMC : M_C k j = colC (b j) k := by
            dsimp [M_C, M_R, colC]; refine Fin.cases (by simp) (fun i ↦ by simp) k
          rw [hMC]
        have hI₁_sum : ∑ a ∈ I₁, colC a k * (u a * complexMonomial a.1 z) =
            (∑ d : ↑I₁, (u d.1 * complexMonomial d.1.1 z) • colC d.1) k := by
          rw [Finset.sum_apply, ← Finset.sum_attach I₁]
          exact Finset.sum_congr rfl fun d _ ↦ by simp [mul_comm]
        have hhk : (∑ a ∈ I₀, colC a k * (u a * complexMonomial a.1 z)) +
            ∑ a ∈ I₁, colC a k * (u a * complexMonomial a.1 z) = 0 := by simpa [colC, I₁] using hk
        rw [hI₀_sum, hI₁_sum] at hhk; simpa using eq_neg_of_add_eq_zero_left hhk
      have hinv_eq := congrArg (M_C⁻¹ *ᵥ ·) hsplit_eq
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M_C hM_C_unit, Matrix.one_mulVec,
        Matrix.mulVec_neg, Matrix.mulVec_sum] at hinv_eq
      ext a
      by_cases ha : a ∈ I₀
      · simp only [paramC, ha, ↓reduceDIte]
        let j := bInv a ha
        have hj := congrFun hinv_eq j; rw [hbInv_spec ha] at hj
        have hMC_inv_col (d : ↑I₁) : (M_C⁻¹ *ᵥ colC d.1) j = ((M_R⁻¹ *ᵥ colR d.1) j : ℂ) := by
          have h1 : M_C *ᵥ (fun l ↦ ((M_R⁻¹ *ᵥ colR d.1) l : ℂ)) = colC d.1 := by
            ext k
            have hcast : (M_C *ᵥ fun l ↦ ((M_R⁻¹ *ᵥ colR d.1) l : ℂ)) k =
                (((M_R *ᵥ fun l ↦ (M_R⁻¹ *ᵥ colR d.1) l) k : ℝ) : ℂ) := by
              simp only [Matrix.mulVec, dotProduct, M_C, Matrix.map_apply, Complex.ofReal_sum,
                Complex.ofReal_mul]; rfl
            rw [hcast, congrFun (hM_mul_colR d) k]
            refine Fin.cases (by simp [colR, colC]) (fun i ↦ by simp [colR, colC]) k
          have h2 := congrArg (M_C⁻¹ *ᵥ ·) h1
          rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M_C hM_C_unit, Matrix.one_mulVec] at h2
          exact (congrFun h2 j).symm
        have hstep : u a * complexMonomial a.1 z =
            (∑ d : ↑I₁, (K_R j d : ℂ) * u d.1 * complexMonomial (d.1.1 - a.1) z) *
              complexMonomial a.1 z := by
          rw [hj, Pi.neg_apply, Finset.sum_apply, ← Finset.sum_neg_distrib, Finset.sum_mul]
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, hMC_inv_col d]
          have hmon_mul : complexMonomial (d.1.1 - a.1) z * complexMonomial a.1 z =
              complexMonomial d.1.1 z := by
            simp only [complexMonomial_def, ← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun i _ ↦ ?_
            rw [Pi.sub_apply, ← zpow_add₀ (mem_complexTorus_iff.mp hz i), sub_add_cancel]
          rw [mul_assoc ((K_R j d : ℂ) * u d.1), hmon_mul]; dsimp [K_R]; simp; ring
        exact mul_right_cancel₀ (complexMonomial_ne_zero a.1 hz) hstep
      · simp only [paramC, ha, ↓reduceDIte]
    have hparamR_sing (w : ↑I₁ → ℝ) {x : Fin n → ℝ} (hx : x ∈ Signomial.posOrthant n) :
        ∀ k : Fin (n + 1), ∑ a : ↑A, colR a k * (paramR w x a * zpowMonomial a.1 x) = 0 := by
      intro k
      rw [← Finset.sum_sdiff (Finset.subset_univ I₀), add_comm]
      have hI₀_sum : ∑ a ∈ I₀, colR a k * (paramR w x a * zpowMonomial a.1 x) =
          ∑ d : ↑I₁, -(colR d.1 k) * (w d * zpowMonomial d.1.1 x) := by
        rw [Finset.sum_image (fun r _ s _ h ↦ hb_inj h)]
        have hterm (j : Fin (n + 1)) :
            colR (b j) k * (paramR w x (b j) * zpowMonomial (b j).1 x) =
              ∑ d : ↑I₁, M_R k j * (K_R j d * w d * zpowMonomial d.1.1 x) := by
          have hbj_mem : b j ∈ I₀ := Finset.mem_image_of_mem b (Finset.mem_univ j)
          have hinv_j : bInv (b j) hbj_mem = j := hb_inj (hbInv_spec hbj_mem)
          simp only [paramR, hbj_mem, ↓reduceDIte, hinv_j, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          have hzmul : zpowMonomial (d.1.1 - (b j).1) x * zpowMonomial (b j).1 x =
              zpowMonomial d.1.1 x := by rw [← zpowMonomial_add _ _ hx, sub_add_cancel]
          rw [show colR (b j) k = M_R k j from rfl,
            mul_assoc _ (zpowMonomial (d.1.1 - (b j).1) x), hzmul]
        simp_rw [hterm]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        have hsum_j : ∑ j : Fin (n + 1), M_R k j * (K_R j d * w d * zpowMonomial d.1.1 x) =
            -(∑ j : Fin (n + 1), M_R k j * (M_R⁻¹ *ᵥ colR d.1) j) *
              (w d * zpowMonomial d.1.1 x) := by
          rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by dsimp [K_R]; ring
        rw [hsum_j, show ∑ j : Fin (n + 1), M_R k j * (M_R⁻¹ *ᵥ colR d.1) j = colR d.1 k from
          congrFun (hM_mul_colR d) k]
      have hI₁_sum : ∑ a ∈ I₁, colR a k * (paramR w x a * zpowMonomial a.1 x) =
          ∑ d : ↑I₁, colR d.1 k * (w d * zpowMonomial d.1.1 x) := by
        rw [← Finset.sum_attach I₁]
        exact Finset.sum_congr rfl fun d _ ↦ by
          have hd : d.1 ∉ I₀ := (Finset.mem_sdiff.mp d.2).2
          simp only [paramR, hd, ↓reduceDIte]
      rw [hI₀_sum, hI₁_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun d _ ↦ by ring
    let u₀ : ↑A → ℝ := fun a ↦ c₀ (eIdx a) * σA a
    let w₀ : ↑I₁ → ℝ := fun d ↦ u₀ d.1
    have hu₀_eq : u₀ = paramR w₀ x₀ := by
      have hz0 : (fun i ↦ (x₀ i : ℂ)) ∈ complexTorus n :=
        mem_complexTorus_iff.mpr fun i ↦ Complex.ofReal_ne_zero.mpr
          (Signomial.mem_posOrthant_iff.mp hx₀_orth i).ne'
      have hu₀_cast : (fun a ↦ (u₀ a : ℂ)) = φ.symm (realToComplexCoeff c₀) := by
        ext a; rw [hφ_symm_apply, realToComplexCoeff_apply]; simp [u₀]
      have hpeq := hparamC_of_sing hz0 (hu₀_cast ▸ hposSing_to_complex hx₀_sing)
      ext a; exact Complex.ofReal_injective ((congrFun hpeq a).trans (hparam_ofReal w₀ x₀ a))
    have hparamR_cont :
        ContinuousAt (fun p : (↑I₁ → ℝ) × (Fin n → ℝ) ↦ paramR p.1 p.2) (w₀, x₀) := by
      refine continuousAt_pi.mpr fun a ↦ ?_
      by_cases ha : a ∈ I₀
      · simp only [paramR, ha, ↓reduceDIte]
        have hterm (d : ↑I₁) : ContinuousAt
            (fun y : (↑I₁ → ℝ) × (Fin n → ℝ) ↦
              K_R (bInv a ha) d * y.1 d * zpowMonomial (d.1.1 - a.1) y.2) (w₀, x₀) := by
          refine (continuousAt_const.mul
            ((continuous_apply d).comp continuous_fst).continuousAt).mul ?_
          show ContinuousAt (fun y : (↑I₁ → ℝ) × (Fin n → ℝ) ↦
            zpowMonomial (d.1.1 - a.1) y.2) _
          have hzpow : ∀ y : (↑I₁ → ℝ) × (Fin n → ℝ),
              zpowMonomial (d.1.1 - a.1) y.2 = ∏ i : Fin n, y.2 i ^ (d.1.1 - a.1) i :=
            fun y ↦ zpowMonomial_def (d.1.1 - a.1) y.2
          simp_rw [hzpow]
          exact tendsto_finsetProd Finset.univ fun i _ ↦
            ((continuous_apply i).comp continuous_snd).continuousAt.zpow₀ ((d.1.1 - a.1) i)
              (Or.inl (Signomial.mem_posOrthant_iff.mp hx₀_orth i).ne')
        exact tendsto_finsetSum Finset.univ fun d _ ↦ hterm d
      · simp only [paramR, ha, ↓reduceDIte]
        exact ((continuous_apply _).comp continuous_fst).continuousAt
    have hopen_sign : IsOpen {u : ↑A → ℝ | ∀ a : ↑A, 0 < u a * σA a} := by
      have heq : {u : ↑A → ℝ | ∀ a : ↑A, 0 < u a * σA a} =
          ⋂ a : ↑A, {u : ↑A → ℝ | 0 < u a * σA a} := by ext u; simp
      rw [heq]; exact isOpen_iInter_of_finite fun a ↦
        isOpen_lt continuous_const ((continuous_apply a).mul continuous_const)
    have hu₀_open : paramR w₀ x₀ ∈ {u : ↑A → ℝ | ∀ a : ↑A, 0 < u a * σA a} := fun a ↦ by
      rw [← hu₀_eq]; dsimp [u₀]; rw [mul_assoc, hσ_mul, mul_one]
      exact mem_posCoeffOrthant_iff.mp hc₀_pos (eIdx a)
    have hnhds_prod :
        {p : (↑I₁ → ℝ) × (Fin n → ℝ) |
          (∀ a : ↑A, 0 < paramR p.1 p.2 a * σA a) ∧ p.2 ∈ Signomial.posOrthant n} ∈ 𝓝 (w₀, x₀) :=
      Filter.inter_mem (hparamR_cont.preimage_mem_nhds (hopen_sign.mem_nhds hu₀_open))
        (continuous_snd.continuousAt.preimage_mem_nhds
          ((Signomial.isOpen_posOrthant n).mem_nhds hx₀_orth))
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hnhds_prod
    obtain ⟨U₁, hU₁, U₂, hU₂, hU_sub⟩ := hnhds_prod
    obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.mem_nhds_iff.mp hU₁
    obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.mem_nhds_iff.mp hU₂
    let boxS : ↑I₁ ⊕ Fin n → Set ℂ := Sum.elim
      (fun d ↦ ((↑) : ℝ → ℂ) '' Set.Ioo (w₀ d - δ₁) (w₀ d + δ₁))
      (fun i ↦ ((↑) : ℝ → ℂ) '' Set.Ioo (x₀ i - δ₂) (x₀ i + δ₂))
    have hboxS_inf : ∀ t : ↑I₁ ⊕ Fin n, (boxS t).Infinite := fun t ↦ by
      cases t with
      | inl d => exact (Set.Ioo_infinite (by linarith)).image Complex.ofReal_injective.injOn
      | inr i => exact (Set.Ioo_infinite (by linarith)).image Complex.ofReal_injective.injOn
    have hbox_mem_Sreal : ∀ w : ↑I₁ → ℝ, ∀ x : Fin n → ℝ,
        (∀ d, w d ∈ Set.Ioo (w₀ d - δ₁) (w₀ d + δ₁)) →
        (∀ i, x i ∈ Set.Ioo (x₀ i - δ₂) (x₀ i + δ₂)) →
        x ∈ Signomial.posOrthant n ∧
          paramC (fun d ↦ (w d : ℂ)) (fun i ↦ (x i : ℂ)) ∈ Sreal := by
      intro w x hw hx
      have hw_ball : w ∈ Metric.ball w₀ δ₁ := by
        rw [Metric.mem_ball, dist_pi_lt_iff hδ₁]; intro d
        rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [(hw d).1], by linarith [(hw d).2]⟩
      have hx_ball : x ∈ Metric.ball x₀ δ₂ := by
        rw [Metric.mem_ball, dist_pi_lt_iff hδ₂]; intro i
        rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩
      obtain ⟨hsign_wx, hx_orth⟩ := hU_sub (Set.mk_mem_prod (hball₁ hw_ball) (hball₂ hx_ball))
      let c : ↑Ac → ℝ := fun d ↦ paramR w x (eIdx.symm d) * σA (eIdx.symm d)
      have hx_sing :
          x ∈ posSingSet (signomialOfNonsigned (castSupport Apos) (castSupport Aneg) c) := by
        rw [← critSystem_eq_zero_iff hx_orth, critSystem_eq_critMatrix_mulVec]
        ext k
        simp only [critMatrix_def, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
        rw [← hparamR_sing w hx_orth k]
        refine (Fintype.sum_equiv eIdx _ _ fun a ↦ ?_).symm
        have he : (eIdx a).1 = castExp a.1 := coe_castUnionSupportEquiv Apos Aneg a
        have hcol : Fin.cases (1 : ℝ) (fun i ↦ (eIdx a).1 i) k = colR a k := by
          refine Fin.cases rfl (fun i ↦ ?_) k; simp [colR, he]
        have hc_a : c (eIdx a) = paramR w x a * σA a := by simp [c]
        have hsig_sq : signVec (castSupport Apos) (castSupport Aneg) (eIdx a) * σA a = 1 :=
          hσ_mul a
        rw [hcol, hc_a, he, castExp_def, monomialRpow_intCast]
        calc colR a k * (paramR w x a * zpowMonomial a.1 x)
            = colR a k * (paramR w x a *
                (signVec (castSupport Apos) (castSupport Aneg) (eIdx a) * σA a) *
                  zpowMonomial a.1 x) := by rw [hsig_sq, mul_one]
          _ = colR a k * signVec (castSupport Apos) (castSupport Aneg) (eIdx a) *
                (paramR w x a * σA a * zpowMonomial a.1 x) := by ring
      refine ⟨hx_orth, realToComplexCoeff c,
        ⟨c, mem_signedDiscriminant_iff.mpr ⟨mem_posCoeffOrthant_iff.mpr fun d ↦ hsign_wx _,
          x, hx_sing⟩, rfl⟩, ?_⟩
      ext a
      rw [hφ_symm_apply, realToComplexCoeff_apply, hparam_ofReal w x a]
      have hca : c (eIdx a) * σA a = paramR w x a := by
        dsimp [c]; rw [Equiv.symm_apply_apply, mul_assoc, hσ_mul, mul_one]
      rw [← Complex.ofReal_mul, hca]
    let M_exp : ℕ := 1 + A.sup (fun a ↦ ∑ i : Fin n, (a i).natAbs)
    have hM_bound (d a : ↑A) (i : Fin n) : 0 ≤ (d.1 i - a.1 i) + (2 * M_exp : ℕ) := by
      have hle (x : ↑A) : (x.1 i).natAbs ≤ M_exp := by
        have h1 : (x.1 i).natAbs ≤ ∑ j : Fin n, (x.1 j).natAbs :=
          Finset.single_le_sum (f := fun j : Fin n ↦ (x.1 j).natAbs) (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_univ i)
        have h2 : ∑ j : Fin n, (x.1 j).natAbs ≤ A.sup (fun y ↦ ∑ j : Fin n, (y j).natAbs) :=
          Finset.le_sup (f := fun y : Fin n → ℤ ↦ ∑ j : Fin n, (y j).natAbs) x.2
        omega
      have hd := hle d; have ha := hle a
      have h1 := neg_abs_le (d.1 i); have h2 := le_abs_self (a.1 i)
      omega
    let shiftPow (d a : ↑A) (i : Fin n) : ℕ := ((d.1 i - a.1 i) + (2 * M_exp : ℕ)).toNat
    let Zprod : MvPolynomial (↑I₁ ⊕ Fin n) ℂ :=
      ∏ i : Fin n, MvPolynomial.X (Sum.inr i) ^ (2 * M_exp)
    let numPoly (a : ↑A) : MvPolynomial (↑I₁ ⊕ Fin n) ℂ :=
      if ha : a ∈ I₀ then
        ∑ d : ↑I₁, MvPolynomial.C (K_R (bInv a ha) d : ℂ) * MvPolynomial.X (Sum.inl d) *
          ∏ i : Fin n, MvPolynomial.X (Sum.inr i) ^ (shiftPow d.1 a i)
      else
        MvPolynomial.X (Sum.inl ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩⟩) * Zprod
    have hnumPoly_eval (w : ↑I₁ → ℂ) {z : Fin n → ℂ} (hz : z ∈ complexTorus n) (a : ↑A) :
        MvPolynomial.aeval (Sum.elim w z) (numPoly a) =
          paramC w z a * (∏ i : Fin n, z i ^ (2 * M_exp)) := by
      have hZeval : MvPolynomial.aeval (Sum.elim w z) Zprod = ∏ i : Fin n, z i ^ (2 * M_exp) := by
        simp [Zprod, map_prod]
      by_cases ha : a ∈ I₀
      · simp only [numPoly, paramC, ha, ↓reduceDIte, map_sum, map_mul, map_prod, map_pow,
          MvPolynomial.aeval_C, MvPolynomial.aeval_X, Sum.elim_inl, Sum.elim_inr, Finset.sum_mul,
          Algebra.algebraMap_self, RingHom.id_apply]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        have hprod : (∏ i : Fin n, z i ^ shiftPow d.1 a i) =
            complexMonomial (d.1.1 - a.1) z * ∏ i : Fin n, z i ^ (2 * M_exp) := by
          rw [complexMonomial_def, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          have hzi : z i ≠ 0 := mem_complexTorus_iff.mp hz i
          rw [← zpow_natCast,
            show ((shiftPow d.1 a i : ℕ) : ℤ) = (d.1.1 i - a.1 i) + (2 * M_exp : ℕ)
              from Int.toNat_of_nonneg (hM_bound d.1 a i),
            zpow_add₀ hzi, zpow_natCast, Pi.sub_apply]
        rw [hprod]; ring
      · simp only [numPoly, paramC, ha, ↓reduceDIte, map_mul, MvPolynomial.aeval_X,
          Sum.elim_inl, hZeval]
    let D : ℕ := P.totalDegree
    let R : MvPolynomial (↑I₁ ⊕ Fin n) ℂ :=
      ∑ m ∈ P.support, MvPolynomial.C (P.coeff m) *
        (∏ a ∈ m.support, (numPoly a) ^ (m a)) * Zprod ^ (D - m.sum fun _ k ↦ k)
    have hR_eval (w : ↑I₁ → ℂ) {z : Fin n → ℂ} (hz : z ∈ complexTorus n) :
        MvPolynomial.aeval (Sum.elim w z) R =
          MvPolynomial.aeval (paramC w z) P * (∏ i : Fin n, z i ^ (2 * M_exp)) ^ D := by
      have hZeval : MvPolynomial.aeval (Sum.elim w z) Zprod = ∏ i : Fin n, z i ^ (2 * M_exp) := by
        simp [Zprod, map_prod]
      conv_rhs => rw [P.as_sum, map_sum, Finset.sum_mul]
      simp only [R, map_sum, map_mul, map_prod, map_pow, MvPolynomial.aeval_C, hZeval]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [MvPolynomial.aeval_monomial, Finsupp.prod]
      have hprod_eq : (∏ a ∈ m.support, (MvPolynomial.aeval (Sum.elim w z) (numPoly a)) ^ (m a)) =
          (∏ a ∈ m.support, (paramC w z a) ^ (m a)) *
            (∏ i : Fin n, z i ^ (2 * M_exp)) ^ (m.sum fun _ k ↦ k) := by
        simp_rw [hnumPoly_eval w hz, mul_pow, Finset.prod_mul_distrib]
        congr 1; rw [Finset.prod_pow_eq_pow_sum]; rfl
      rw [hprod_eq, mul_assoc, mul_assoc, ← pow_add,
        Nat.add_sub_of_le (MvPolynomial.le_totalDegree hm)]
      simp only [Algebra.algebraMap_self, RingHom.id_apply]; ring
    have hR_vanish : R ∈ MvPolynomial.vanishingIdeal ℂ (Set.univ.pi boxS) := by
      intro v hv
      choose w hw_mem hw_eq using fun d : ↑I₁ ↦ (hv (Sum.inl d) trivial)
      choose x hx_mem hx_eq using fun i : Fin n ↦ (hv (Sum.inr i) trivial)
      have hv_eq : v = Sum.elim (fun d ↦ (w d : ℂ)) (fun i ↦ (x i : ℂ)) := by
        ext t; cases t with | inl d => exact (hw_eq d).symm | inr i => exact (hx_eq i).symm
      obtain ⟨hx_orth, hmem_S⟩ := hbox_mem_Sreal w x hw_mem hx_mem
      have hz_torus : (fun i ↦ (x i : ℂ)) ∈ complexTorus n :=
        mem_complexTorus_iff.mpr fun i ↦ Complex.ofReal_ne_zero.mpr
          (Signomial.mem_posOrthant_iff.mp hx_orth i).ne'
      rw [hv_eq, hR_eval _ hz_torus, hP_Sreal _ hmem_S, zero_mul]
    have hR_zero : R = 0 := Ideal.mem_bot.mp
      (MvPolynomial.vanishingIdeal_pi_eq_bot (k := ℂ) hboxS_inf ▸ hR_vanish)
    obtain ⟨z', hz'_sing⟩ := hc'
    have hz'_torus : z' ∈ complexTorus n := (mem_complexSingSet_iff.mp hz'_sing).1
    have hR_eval' := hR_eval (fun d : ↑I₁ ↦ c' d.1) hz'_torus
    rw [hR_zero, map_zero, ← hparamC_of_sing hz'_torus hz'_sing] at hR_eval'
    have hZ_ne : (∏ i : Fin n, z' i ^ (2 * M_exp)) ^ D ≠ 0 :=
      pow_ne_zero D (Finset.prod_ne_zero_iff.mpr fun i _ ↦
        pow_ne_zero _ (mem_complexTorus_iff.mp hz'_torus i))
    exact (mul_eq_zero.mp hR_eval'.symm).resolve_right hZ_ne
  · rw [Finset.not_nonempty_iff_eq_empty] at hAne
    have heq : c' = φ.symm (realToComplexCoeff c₀) := by
      ext a; exact absurd (hAne ▸ a.2) (Finset.notMem_empty a.1)
    rw [heq]
    exact hP_Sreal _ ⟨realToComplexCoeff c₀, ⟨c₀, hc₀, rfl⟩, rfl⟩

end ZariskiClosure

end Papers.arxiv_2512_07373
