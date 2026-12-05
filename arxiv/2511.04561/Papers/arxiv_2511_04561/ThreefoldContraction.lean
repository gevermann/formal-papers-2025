module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mattia Morbello, "Moduli space of
   connections on rational irregular curves", arXiv:2511.04561,
   https://arxiv.org/abs/2511.04561. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2511.04561/README.md.
-/

public import Papers.arxiv_2511_04561.CurveCompactification
public import Papers.arxiv_2511_04561.CurveCompactificationA1
public import Papers.arxiv_2511_04561.ExtensionBundle

import all Papers.arxiv_2511_04561.CurveBlowups
import all Papers.arxiv_2511_04561.CurveCompactification
import all Papers.arxiv_2511_04561.ExtensionBundle
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.LinearCombination

/-!
# Threefold Contraction `X → X̂`, Local `A₁ × 𝔸¹` Singularity, and Hirzebruch Components

Formalization of the geometric contraction morphism `π̂ : X → X̂` of Proposition 4.24
(`main.tex` lines 1469–1486) together with explicit Hirzebruch-surface identifications of the
restricted `ℙ¹`-bundles inside `CompactThreefoldX` (`X = ℙ(𝒪 ⊕ 𝒪_{M̃}(D))`), under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Contraction morphism `contractAInfThreefold : CompactThreefoldX → ContractedThreefoldXHat`:**
   contracts each horizontal fiber `C_z = ℙ¹ × {z} ⊂ 𝒜_∞` (`horizontalFiberAInf z`) to a point,
   descending `anticanonicalMap ∘ compactThreefoldProj` to `contractedThreefoldProj : X̂ → BarM`,
   inducing a bijection `surfaceAInfXᶜ → singularLineXHatᶜ`, identifying the singular locus
   `singularLineXHat ≃ P1Point`, and identifying each singular fiber with `horizontalFiberAInf z`.
2. **Local `A₁ × 𝔸¹` singularity chart ring:** constructs the 6-variable chart ring
   `barMThreefoldChartRing` around `{pSing} × 𝔸¹`, proves an explicit `ℂ`-algebra isomorphism
   `barMThreefoldChartRingEquiv : barMThreefoldChartRing ≃ₐ[ℂ] duValA1TimesA1Ring`, verifies via
   `isSingularAt` that the singular locus is precisely the 1-dimensional line
   `{0} × 𝔸¹`, and packages the complete Proposition 4.24 (`prop_4_24_contract_AInf_full`).
3. **Explicit Hirzebruch surfaces `HirzebruchSurface n` (`𝔽_n = ℙ(𝒪 ⊕ 𝒪(n))`):** constructs
   `HirzebruchSurface n` as the 2-chart projective bundle quotient of `(Bool × ℂ) × P1Point` with
   transition `(false, z, [u : v]) ~ (true, z⁻¹, [u : z^(-n) * v])`, base projection
   `hirzebruchProj`, and disjoint sections `hirzebruchZeroSection` / `hirzebruchInfSection`.
4. **Cocycle-derived surface isomorphisms inside `CompactThreefoldX`:** proves directly from
   `extCocycle` that the restricted `ℙ¹`-bundles over `mtA0`, `mtB01`, `mtBInf0`, and `mtBInfInf`
   are isomorphic to `HirzebruchSurface 1` (`𝔽₁`), and that every generic fiber `mtGenericT t₀`
   (`t₀ ∈ ℂˣ`) is isomorphic to `HirzebruchSurface 2` (`𝔽₂`), preserving the base projection,
   matching the `0`/`∞` sections (`S_0` to `hirzebruchInfSection` and `S_∞` to
   `hirzebruchZeroSection`), and verifying exact algebraic chart-transition formulas.

## Main declarations

- `contractAInfThreefoldSetoid`, `ContractedThreefoldXHat`, `contractAInfThreefold`,
  `contractedThreefoldProj`, `singularLineXHat`, `contractAInfThreefold_bijOn_compl`,
  `singularLineXHatEquivP1`, `horizontalFiberAInfEquivP1`,
  `contractAInfThreefold_preimage_singular`
- `barMThreefoldChartIdeal`, `barMThreefoldChartRing`, `duValA1TimesA1Poly`, `duValA1TimesA1Ring`,
  `barMThreefoldChartRingEquiv`, `duValA1TimesA1Poly_isSingularAt_iff`,
  `prop_4_24_contract_AInf_full`
- `mkP1_z_one_ne_zero`, `mkP1_one_w_ne_zero`, `HirzebruchSurface`, `hirzebruchSetoid`,
  `hirzebruchProj`, `hirzebruchZeroSection`, `hirzebruchInfSection`, `hirzebruchZeroEquivP1ProdP1`
- `surfaceA0EquivHirzebruch1`, `surfaceB01EquivHirzebruch1`, `surfaceBInf0EquivHirzebruch1`,
  `surfaceBInfInfEquivHirzebruch1`, `mtGenericT`, `surfaceGenericTEquivHirzebruch2`
-/

public section

open AlgebraicGeometry MvPolynomial
open scoped LinearAlgebra.Projectivization

namespace Papers.arxiv_2511_04561

noncomputable section

/-! ### Section 1: Contraction Morphism `CompactThreefoldX → ContractedThreefoldXHat` -/

/-- Equivalence relation on `CompactThreefoldX` collapsing each horizontal fiber
`horizontalFiberAInf z ⊂ surfaceAInfX` to a single point (`main.tex` lines 1473–1484). -/
def contractAInfThreefoldSetoid : Setoid CompactThreefoldX where
  r x₁ x₂ :=
    x₁ = x₂ ∨
      ∃ (h₁ : x₁ ∈ surfaceAInfX) (h₂ : x₂ ∈ surfaceAInfX),
        (surfaceAInfXEquivP1ProdP1 ⟨x₁, h₁⟩).2 = (surfaceAInfXEquivP1ProdP1 ⟨x₂, h₂⟩).2
  iseqv :=
    { refl := fun _ ↦ Or.inl rfl
      symm := fun h ↦ h.elim (fun he ↦ Or.inl he.symm) fun ⟨h₁, h₂, heq⟩ ↦ Or.inr ⟨h₂, h₁, heq.symm⟩
      trans := fun h₁₂ h₂₃ ↦ by
        rcases h₁₂ with rfl | ⟨h₁, h₂, heq₁⟩
        · exact h₂₃
        · rcases h₂₃ with rfl | ⟨_, h₃, heq₂⟩
          · exact Or.inr ⟨h₁, h₂, heq₁⟩
          · exact Or.inr ⟨h₁, h₃, heq₁.trans heq₂⟩ }

/-- The contracted threefold `X̂ = X / (𝒜_∞ → ℙ¹)` obtained by contracting the horizontal fibers
of `𝒜_∞ ⊂ X` (`main.tex` line 1480). -/
abbrev ContractedThreefoldXHat : Type := Quotient contractAInfThreefoldSetoid

/-- Contraction morphism `π̂ : X → X̂` (`main.tex` line 1480). -/
def contractAInfThreefold : CompactThreefoldX → ContractedThreefoldXHat :=
  Quotient.mk contractAInfThreefoldSetoid

theorem contractAInfThreefold_def :
    contractAInfThreefold = Quotient.mk contractAInfThreefoldSetoid := by rfl

/-- Induced projection `X̂ → M̄` descending `anticanonicalMap ∘ compactThreefoldProj`. -/
def contractedThreefoldProj : ContractedThreefoldXHat → BarM :=
  Quotient.lift
    (fun x ↦ ⟨anticanonicalMap (compactThreefoldProj x), compactThreefoldProj x, rfl⟩)
    (fun _ _ h ↦ by
      rcases h with rfl | ⟨h₁, h₂, _⟩
      · rfl
      · exact Subtype.ext (((anticanonicalMap_eq_pSing_iff _).mpr h₁).trans
          ((anticanonicalMap_eq_pSing_iff _).mpr h₂).symm))

theorem contractedThreefoldProj_mk (x : CompactThreefoldX) :
    (contractedThreefoldProj (contractAInfThreefold x)).1 =
      anticanonicalMap (compactThreefoldProj x) := by rfl

/-- The singular curve `L_sing = π̂(𝒜_∞) ⊂ X̂` of `A₁`-singularities over `pSing ∈ M̄`. -/
def singularLineXHat : Set ContractedThreefoldXHat := contractAInfThreefold '' surfaceAInfX

theorem singularLineXHat_def : singularLineXHat = contractAInfThreefold '' surfaceAInfX := by rfl

theorem contractAInfThreefold_mem_singularLineXHat_iff (x : CompactThreefoldX) :
    contractAInfThreefold x ∈ singularLineXHat ↔ x ∈ surfaceAInfX := by
  refine ⟨?_, fun hx ↦ ⟨x, hx, rfl⟩⟩
  rintro ⟨y, hy, hxy⟩; exact (Quotient.exact hxy).elim (· ▸ hy) fun ⟨_, hx, _⟩ ↦ hx

theorem contractedThreefoldProj_eq_pSing_iff (q : ContractedThreefoldXHat) :
    (contractedThreefoldProj q).1 = pSing ↔ q ∈ singularLineXHat := by
  induction q using Quotient.ind with
  | _ x =>
    rw [show Quotient.mk contractAInfThreefoldSetoid x = contractAInfThreefold x from rfl,
      contractedThreefoldProj_mk, anticanonicalMap_eq_pSing_iff,
      contractAInfThreefold_mem_singularLineXHat_iff]; rfl

/-- `π̂ : X → X̂` restricts to a bijection `X \ 𝒜_∞ → X̂ \ L_sing`. -/
theorem contractAInfThreefold_bijOn_compl :
    Set.BijOn contractAInfThreefold surfaceAInfXᶜ singularLineXHatᶜ := by
  refine ⟨fun x hx hmem ↦ hx ((contractAInfThreefold_mem_singularLineXHat_iff x).mp hmem), ?_, ?_⟩
  · intro x₁ hx₁ _ _ hEq
    exact (Quotient.exact hEq).elim id fun ⟨h₁, _, _⟩ ↦ (hx₁ h₁).elim
  · intro q hq; obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    exact ⟨x, fun hx ↦ hq ((contractAInfThreefold_mem_singularLineXHat_iff x).mpr hx), rfl⟩

private def singularLineCoord : ContractedThreefoldXHat → P1Point :=
  Quotient.lift
    (fun x ↦ by
      classical
      exact if h : x ∈ surfaceAInfX then (surfaceAInfXEquivP1ProdP1 ⟨x, h⟩).2 else p1Zero)
    (fun _ _ h ↦ by
      classical
      rcases h with rfl | ⟨h₁, h₂, heq⟩
      · rfl
      · simp only [h₁, h₂, ↓reduceDIte, heq])

private theorem singularLineCoord_mk_of_mem {x : CompactThreefoldX} (hx : x ∈ surfaceAInfX) :
    singularLineCoord (contractAInfThreefold x) = (surfaceAInfXEquivP1ProdP1 ⟨x, hx⟩).2 := by
  classical
  change (if h : x ∈ surfaceAInfX then (surfaceAInfXEquivP1ProdP1 ⟨x, h⟩).2 else p1Zero) = _
  simp only [hx, ↓reduceDIte]

/-- The image `L_sing = π̂(𝒜_∞) ⊂ X̂` is a smooth `ℙ¹_ℂ` of `A₁`-singularities. -/
def singularLineXHatEquivP1 : singularLineXHat ≃ P1Point where
  toFun p := singularLineCoord p.1
  invFun z :=
    let x := surfaceAInfXEquivP1ProdP1.symm (p1Zero, z)
    ⟨contractAInfThreefold x.1, ⟨x.1, x.2, rfl⟩⟩
  left_inv p := by
    rcases p with ⟨q, x, hx, rfl⟩; apply Subtype.ext; apply Quotient.sound
    refine Or.inr ⟨(surfaceAInfXEquivP1ProdP1.symm _).2, hx, ?_⟩
    simp only [Subtype.coe_eta, Equiv.apply_symm_apply, singularLineCoord_mk_of_mem hx]
  right_inv z := by
    dsimp only; rw [singularLineCoord_mk_of_mem (surfaceAInfXEquivP1ProdP1.symm (p1Zero, z)).2]
    simp only [Subtype.coe_eta, Equiv.apply_symm_apply]

/-- Every horizontal fiber `horizontalFiberAInf z ⊂ 𝒜_∞` is isomorphic to `ℙ¹_ℂ`. -/
def horizontalFiberAInfEquivP1 (z : P1Point) : horizontalFiberAInf z ≃ P1Point where
  toFun p := (surfaceAInfXEquivP1ProdP1 ⟨p.1, p.2.1⟩).1
  invFun q :=
    let x := surfaceAInfXEquivP1ProdP1.symm (q, z)
    ⟨x.1, x.2, by simp only [x, Subtype.coe_eta, Equiv.apply_symm_apply]⟩
  left_inv p := by
    apply Subtype.ext
    have hpair : ((surfaceAInfXEquivP1ProdP1 ⟨p.1, p.2.1⟩).1, z) =
        surfaceAInfXEquivP1ProdP1 ⟨p.1, p.2.1⟩ := Prod.ext rfl p.2.2.symm
    change (surfaceAInfXEquivP1ProdP1.symm _).1 = p.1; rw [hpair, Equiv.symm_apply_apply]
  right_inv q := by
    change (surfaceAInfXEquivP1ProdP1 (surfaceAInfXEquivP1ProdP1.symm (q, z))).1 = q
    simp only [Equiv.apply_symm_apply]

/-- The fiber of `π̂ : X → X̂` over each point `p ∈ L_sing` is precisely the horizontal fiber
`horizontalFiberAInf (singularLineXHatEquivP1 p) ≃ ℙ¹_ℂ`. -/
theorem contractAInfThreefold_preimage_singular (p : singularLineXHat) :
    contractAInfThreefold ⁻¹' {p.1} = horizontalFiberAInf (singularLineXHatEquivP1 p) := by
  rcases p with ⟨q, y, hy, rfl⟩; ext x
  simp only [Set.mem_preimage, Set.mem_singleton_iff, horizontalFiberAInf_def, Set.mem_ofPred_eq]
  change contractAInfThreefold x = contractAInfThreefold y ↔
    ∃ h : x ∈ surfaceAInfX,
      (surfaceAInfXEquivP1ProdP1 ⟨x, h⟩).2 = singularLineCoord (contractAInfThreefold y)
  rw [singularLineCoord_mk_of_mem hy]
  refine ⟨fun hxy ↦ (Quotient.exact hxy).elim (fun h ↦ h.symm ▸ ⟨hy, rfl⟩)
      fun ⟨hx, _, heq⟩ ↦ ⟨hx, heq⟩,
    fun ⟨hx, heq⟩ ↦ Quotient.sound (Or.inr ⟨hx, hy, heq⟩)⟩

/-! ### Section 2: Local `A₁ × 𝔸¹` Singularity Chart Ring and Full Proposition 4.24 -/

/-- Ideal of the local affine chart `{Z₀ = 1} × 𝔸¹_P` of `X̂` around `{pSing} × 𝔸¹` in
`ℂ[z₁, z₂, z₃, z₄, z₅, P]`, lifting `barMChartIdeal` along `Fin.castSucc : Fin 5 → Fin 6`. -/
def barMThreefoldChartIdeal : Ideal (MvPolynomial (Fin 6) ℂ) :=
  Ideal.map (MvPolynomial.rename Fin.castSucc) barMChartIdeal

theorem barMThreefoldChartIdeal_def :
    barMThreefoldChartIdeal = Ideal.map (MvPolynomial.rename Fin.castSucc) barMChartIdeal := by rfl

/-- Local coordinate ring `barMChartZ0Ring ⊗ ℂ[P]` of `X̂` on `{Z₀ ≠ 0} × 𝔸¹`. -/
abbrev barMThreefoldChartRing : Type := MvPolynomial (Fin 6) ℂ ⧸ barMThreefoldChartIdeal

/-- Local hypersurface equation `z₁ z₃ - z₂² ∈ ℂ[z₁, z₂, z₃, P]` of the `A₁ × 𝔸¹` singularity. -/
def duValA1TimesA1Poly : MvPolynomial (Fin 4) ℂ :=
  MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 1 ^ 2

theorem duValA1TimesA1Poly_def :
    duValA1TimesA1Poly = MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 1 ^ 2 := by rfl

/-- Reduced 4-variable coordinate ring `ℂ[z₁, z₂, z₃, P] / (z₁ z₃ - z₂²)` of `A₁ × 𝔸¹`. -/
abbrev duValA1TimesA1Ring : Type :=
  MvPolynomial (Fin 4) ℂ ⧸ Ideal.span ({duValA1TimesA1Poly} : Set (MvPolynomial (Fin 4) ℂ))

/-- Explicit `ℂ`-algebra isomorphism identifying the local chart ring of `X̂` around `{pSing} × 𝔸¹`
with `ℂ[z₁, z₂, z₃, P] / (z₁ z₃ - z₂²)` (`A₁ × 𝔸¹`), lifting `barMChartZ0RingEquivChartRing`. -/
def barMThreefoldChartRingEquiv : barMThreefoldChartRing ≃ₐ[ℂ] duValA1TimesA1Ring :=
  let qI : Ideal (MvPolynomial (Fin 4) ℂ) := Ideal.span {duValA1TimesA1Poly}
  let mk4 : MvPolynomial (Fin 4) ℂ →ₐ[ℂ] duValA1TimesA1Ring := Ideal.Quotient.mkₐ ℂ qI
  let mk6 : MvPolynomial (Fin 6) ℂ →ₐ[ℂ] barMThreefoldChartRing :=
    Ideal.Quotient.mkₐ ℂ barMThreefoldChartIdeal
  let fPoly : MvPolynomial (Fin 6) ℂ →ₐ[ℂ] MvPolynomial (Fin 4) ℂ :=
    MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2,
      MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 * MvPolynomial.X 1,
      MvPolynomial.X 1 * MvPolynomial.X 2 - MvPolynomial.X 1 ^ 2, MvPolynomial.X 3]
  let gPoly : MvPolynomial (Fin 4) ℂ →ₐ[ℂ] MvPolynomial (Fin 6) ℂ :=
    MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2, MvPolynomial.X 5]
  have hf : ∀ p ∈ barMThreefoldChartIdeal, (mk4.comp fPoly) p = 0 := by
    have hle : barMThreefoldChartIdeal ≤ RingHom.ker (mk4.comp fPoly).toRingHom := by
      rw [barMThreefoldChartIdeal_def, Ideal.map_le_iff_le_comap, barMChartIdeal_def, Ideal.span_le]
      intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rw [SetLike.mem_coe, Ideal.mem_comap, RingHom.mem_ker]
      change mk4 (fPoly (MvPolynomial.rename Fin.castSucc p)) = 0
      rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · rw [show fPoly (MvPolynomial.rename Fin.castSucc _) = duValA1TimesA1Poly by
          simp [fPoly, duValA1TimesA1Poly]]
        exact Ideal.subset_span (Set.mem_singleton _)
      · rw [show fPoly (MvPolynomial.rename Fin.castSucc _) =
            MvPolynomial.X 1 * duValA1TimesA1Poly by simp [fPoly, duValA1TimesA1Poly]; ring]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))
      · rw [show fPoly (MvPolynomial.rename Fin.castSucc _) =
            MvPolynomial.X 1 * duValA1TimesA1Poly by simp [fPoly, duValA1TimesA1Poly]; ring]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))
      · rw [show fPoly (MvPolynomial.rename Fin.castSucc _) = 0 by simp [fPoly]]
        exact Ideal.zero_mem _
      · rw [show fPoly (MvPolynomial.rename Fin.castSucc _) = 0 by simp [fPoly]]
        exact Ideal.zero_mem _
    exact fun p hp ↦ hle hp
  have hg : ∀ p ∈ qI, (mk6.comp gPoly) p = 0 := by
    have hle : qI ≤ RingHom.ker (mk6.comp gPoly).toRingHom := by
      rw [Ideal.span_le]; rintro p rfl
      rw [SetLike.mem_coe, RingHom.mem_ker]
      change mk6 (gPoly duValA1TimesA1Poly) = 0
      rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem,
        show gPoly duValA1TimesA1Poly = MvPolynomial.rename Fin.castSucc
          (MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 1 ^ 2) by
          simp [gPoly, duValA1TimesA1Poly], barMThreefoldChartIdeal_def]
      exact Ideal.mem_map_of_mem _ (by rw [barMChartIdeal_def]; exact Ideal.subset_span (by simp))
    exact fun p hp ↦ hle hp
  let toF := Ideal.Quotient.liftₐ barMThreefoldChartIdeal (mk4.comp fPoly) hf
  let invF := Ideal.Quotient.liftₐ qI (mk6.comp gPoly) hg
  have hcompL : (invF.comp toF).comp mk6 = mk6 := by
    apply MvPolynomial.algHom_ext; intro i
    change mk6 (gPoly (fPoly (MvPolynomial.X i))) = mk6 (MvPolynomial.X i)
    fin_cases i
    · simp [fPoly, gPoly]
    · simp [fPoly, gPoly]
    · simp [fPoly, gPoly]
    · simp only [mk6, Ideal.Quotient.mkₐ_eq_mk]; rw [Ideal.Quotient.eq]
      change gPoly (fPoly (MvPolynomial.X 3)) - MvPolynomial.X 3 ∈ barMThreefoldChartIdeal
      rw [show gPoly (fPoly (MvPolynomial.X 3)) - MvPolynomial.X 3 =
          -(MvPolynomial.rename Fin.castSucc
            (MvPolynomial.X 3 + MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 1 ^ 2)) by
        simp [fPoly, gPoly]; ring, barMThreefoldChartIdeal_def]
      exact Submodule.neg_mem _ (Ideal.mem_map_of_mem _
        (by rw [barMChartIdeal_def]; exact Ideal.subset_span (by simp)))
    · simp only [mk6, Ideal.Quotient.mkₐ_eq_mk]; rw [Ideal.Quotient.eq]
      change gPoly (fPoly (MvPolynomial.X 4)) - MvPolynomial.X 4 ∈ barMThreefoldChartIdeal
      rw [show gPoly (fPoly (MvPolynomial.X 4)) - MvPolynomial.X 4 =
          -(MvPolynomial.rename Fin.castSucc
            (MvPolynomial.X 4 + MvPolynomial.X 1 ^ 2 - MvPolynomial.X 1 * MvPolynomial.X 2)) by
        simp [fPoly, gPoly]; ring, barMThreefoldChartIdeal_def]
      exact Submodule.neg_mem _ (Ideal.mem_map_of_mem _
        (by rw [barMChartIdeal_def]; exact Ideal.subset_span (by simp)))
    · simp [fPoly, gPoly]
  have hcompR : (toF.comp invF).comp mk4 = mk4 := by
    apply MvPolynomial.algHom_ext; intro i
    change mk4 (fPoly (gPoly (MvPolynomial.X i))) = mk4 (MvPolynomial.X i)
    fin_cases i <;> simp [fPoly, gPoly]
  AlgEquiv.ofAlgHom toF invF
    (Ideal.Quotient.algHom_ext ℂ hcompR) (Ideal.Quotient.algHom_ext ℂ hcompL)

/-- The singular locus of `z₁ z₃ - z₂² = 0` in `ℂ⁴` is precisely the 1-dimensional affine line
`{0} × 𝔸¹` (`v 0 = v 1 = v 2 = 0`, arbitrary `v 3`), matching `singularLineXHat`. -/
theorem duValA1TimesA1Poly_isSingularAt_iff (v : Fin 4 → ℂ) :
    isSingularAt duValA1TimesA1Poly v ↔ v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0 := by
  rw [isSingularAt_iff, duValA1TimesA1Poly_def]
  set f : MvPolynomial (Fin 4) ℂ := MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 1 ^ 2
  have hp0 : MvPolynomial.pderiv (0 : Fin 4) f = MvPolynomial.X 2 := by
    simp [f, MvPolynomial.pderiv_X, pow_two]
  have hp1 : MvPolynomial.pderiv (1 : Fin 4) f = -(2 * MvPolynomial.X 1) := by
    simp [f, MvPolynomial.pderiv_X, pow_two]; ring
  have hp2 : MvPolynomial.pderiv (2 : Fin 4) f = MvPolynomial.X 0 := by
    simp [f, MvPolynomial.pderiv_X, pow_two]
  have hp3 : MvPolynomial.pderiv (3 : Fin 4) f = 0 := by simp [f, MvPolynomial.pderiv_X, pow_two]
  refine ⟨fun ⟨_, hder⟩ ↦ ?_, fun ⟨hv0, hv1, hv2⟩ ↦ ⟨by simp [f, hv0, hv1, hv2], fun i ↦ ?_⟩⟩
  · have hv1' : -(2 * v 1) = 0 := by simpa [hp1] using hder 1
    exact ⟨by simpa [hp2] using hder 2,
      (mul_eq_zero.mp (by linear_combination -hv1' : (2 : ℂ) * v 1 = 0)).resolve_left two_ne_zero,
      by simpa [hp0] using hder 0⟩
  · fin_cases i <;> simp [hp0, hp1, hp2, hp3, hv0, hv1, hv2]

/-- **Complete Proposition 4.24 (`main.tex` lines 1469–1486):** `𝒜_∞ ≃ ℙ¹ × ℙ¹`, the contraction
morphism `π̂ : X → X̂` is a bijection on `X \ 𝒜_∞ → X̂ \ L_sing`, collapses each horizontal fiber
`C_z ≃ ℙ¹` to a point of `L_sing ≃ ℙ¹` over `pSing ∈ M̄`, has local chart ring isomorphic to
`A₁ × 𝔸¹` with singular locus `{0} × 𝔸¹`, and has unique discrepancy `α = 0` (strictly canonical
singularities). -/
theorem prop_4_24_contract_AInf_full :
    Nonempty (surfaceAInfX ≃ P1Point × P1Point) ∧
    Set.BijOn contractAInfThreefold surfaceAInfXᶜ singularLineXHatᶜ ∧
    Nonempty (singularLineXHat ≃ P1Point) ∧
    (∀ p : singularLineXHat,
      contractAInfThreefold ⁻¹' {p.1} = horizontalFiberAInf (singularLineXHatEquivP1 p)) ∧
    (∀ z : P1Point, Nonempty (horizontalFiberAInf z ≃ P1Point)) ∧
    (∀ q : ContractedThreefoldXHat, (contractedThreefoldProj q).1 = pSing ↔ q ∈ singularLineXHat) ∧
    Nonempty (barMThreefoldChartRing ≃ₐ[ℂ] duValA1TimesA1Ring) ∧
    (∀ v : Fin 4 → ℂ, isSingularAt duValA1TimesA1Poly v ↔ v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0) ∧
    (∀ α : ℚ, surfaceAInfDiscrepancyEq α ↔ α = 0) ∧
    (∃! α : ℚ, surfaceAInfDiscrepancyEq α) ∧
    (∀ α : ℚ, surfaceAInfDiscrepancyEq α → 0 ≤ α ∧ ¬ (0 < α)) :=
  let h := prop_4_24_contract_AInf_canonical
  ⟨h.1, contractAInfThreefold_bijOn_compl, ⟨singularLineXHatEquivP1⟩,
   contractAInfThreefold_preimage_singular, fun z ↦ ⟨horizontalFiberAInfEquivP1 z⟩,
   contractedThreefoldProj_eq_pSing_iff, ⟨barMThreefoldChartRingEquiv⟩,
   duValA1TimesA1Poly_isSingularAt_iff, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩

/-! ### Section 3: Explicit Hirzebruch Surfaces `HirzebruchSurface n` (`𝔽_n`) -/

/-- Nonvanishing proof for the affine chart vector `![z, 1] ∈ ℂ²`. -/
theorem mkP1_z_one_ne_zero (z : ℂ) : (![z, 1] : Fin 2 → ℂ) ≠ 0 :=
  Function.ne_iff.mpr ⟨1, one_ne_zero⟩

/-- Nonvanishing proof for the infinity chart vector `![1, w] ∈ ℂ²`. -/
theorem mkP1_one_w_ne_zero (w : ℂ) : (![1, w] : Fin 2 → ℂ) ≠ 0 :=
  Function.ne_iff.mpr ⟨0, one_ne_zero⟩

private theorem rep_mkP1_tc (v : Fin 2 → ℂ) (hv : v ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ (mkP1 v hv).rep = c • v :=
  mkP1_eq_mkP1_iff.mp (by rw [mkP1_def]; exact (mkP1 v hv).mk_rep)

private theorem p1_rep_fst_ne_zero_tc {p : P1Point} (h1 : p.rep 1 = 0) : p.rep 0 ≠ 0 :=
  fun h0 ↦ p.rep_ne_zero (funext fun i ↦ by fin_cases i <;> assumption)

private theorem p1_rep_snd_ne_zero_tc {p : P1Point} (h0 : p.rep 0 = 0) : p.rep 1 ≠ 0 :=
  fun h1 ↦ p.rep_ne_zero (funext fun i ↦ by fin_cases i <;> assumption)

private theorem eq_p1Inf_of_rep_one_tc {p : P1Point} (h1 : p.rep 1 = 0) : p = p1Inf := by
  rw [← p.mk_rep, ← mkP1_def, p1Inf_def, mkP1_eq_iff_cross]; simp [h1]

private theorem eq_p1One_of_rep_eq_tc {p : P1Point} (h01 : p.rep 0 = p.rep 1) : p = p1One := by
  rw [← p.mk_rep, ← mkP1_def, p1One_def, mkP1_eq_iff_cross]; simp [h01]

private theorem p1_rep_eq_zero_of_p1Zero_tc {p : P1Point} (h : p = p1Zero) :
    p.rep 0 = 0 ∧ p.rep 1 ≠ 0 := by
  have hmk : mkP1 p.rep p.rep_ne_zero = p1Zero := by rw [mkP1_def, p.mk_rep]; exact h
  rw [p1Zero_def, mkP1_eq_iff_cross] at hmk
  exact ⟨by simpa using hmk, p1_rep_snd_ne_zero_tc (by simpa using hmk)⟩

private theorem p1_rep_eq_zero_of_p1Inf_tc {p : P1Point} (h : p = p1Inf) :
    p.rep 1 = 0 ∧ p.rep 0 ≠ 0 := by
  have hmk : mkP1 p.rep p.rep_ne_zero = p1Inf := by rw [mkP1_def, p.mk_rep]; exact h
  rw [p1Inf_def, mkP1_eq_iff_cross] at hmk
  exact ⟨by simpa using hmk.symm, p1_rep_fst_ne_zero_tc (by simpa using hmk.symm)⟩

private theorem p1_rep_eq_of_p1One_tc {p : P1Point} (h : p = p1One) :
    p.rep 0 = p.rep 1 ∧ p.rep 0 ≠ 0 := by
  have hmk : mkP1 p.rep p.rep_ne_zero = p1One := by rw [mkP1_def, p.mk_rep]; exact h
  rw [p1One_def, mkP1_eq_iff_cross] at hmk
  have heq : p.rep 0 = p.rep 1 := by simpa using hmk
  exact ⟨heq, fun h0 ↦ p.rep_ne_zero (funext fun i ↦ by fin_cases i <;> [exact h0; exact heq ▸ h0])⟩

private theorem mkP1_z_one_rep (z : ℂ) :
    (mkP1 ![z, 1] (mkP1_z_one_ne_zero z)).rep 1 ≠ 0 ∧
      (mkP1 ![z, 1] (mkP1_z_one_ne_zero z)).rep 0 /
        (mkP1 ![z, 1] (mkP1_z_one_ne_zero z)).rep 1 = z := by
  obtain ⟨c, hc, hrep⟩ := rep_mkP1_tc ![z, 1] (mkP1_z_one_ne_zero z)
  have h0 : (mkP1 ![z, 1] (mkP1_z_one_ne_zero z)).rep 0 = c * z := by simpa using congrFun hrep 0
  have h1 : (mkP1 ![z, 1] (mkP1_z_one_ne_zero z)).rep 1 = c := by simpa using congrFun hrep 1
  exact ⟨h1 ▸ hc, by rw [h0, h1]; field_simp [hc]⟩

private theorem mkP1_one_w_rep (w : ℂ) :
    (mkP1 ![1, w] (mkP1_one_w_ne_zero w)).rep 0 ≠ 0 ∧
      (mkP1 ![1, w] (mkP1_one_w_ne_zero w)).rep 1 /
        (mkP1 ![1, w] (mkP1_one_w_ne_zero w)).rep 0 = w := by
  obtain ⟨c, hc, hrep⟩ := rep_mkP1_tc ![1, w] (mkP1_one_w_ne_zero w)
  have h0 : (mkP1 ![1, w] (mkP1_one_w_ne_zero w)).rep 0 = c := by simpa using congrFun hrep 0
  have h1 : (mkP1 ![1, w] (mkP1_one_w_ne_zero w)).rep 1 = c * w := by simpa using congrFun hrep 1
  exact ⟨h0 ▸ hc, by rw [h0, h1]; field_simp [hc]⟩

private theorem mkP1_rep_div_eq_self {q : P1Point} (hq1 : q.rep 1 ≠ 0) :
    mkP1 ![q.rep 0 / q.rep 1, 1] (mkP1_z_one_ne_zero _) = q := by
  conv_rhs => rw [← q.mk_rep, ← mkP1_def]
  rw [mkP1_eq_iff_cross]; simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hq1]

private theorem swapP1Vec_ne_zero (p : P1Point) : ![p.rep 1, p.rep 0] ≠ 0 :=
  fun h0 ↦ p.rep_ne_zero (funext fun i ↦ by
    fin_cases i <;> [exact congrFun h0 1; exact congrFun h0 0])

/-- Involution `[u : v] ↦ [v : u]` on `ℙ¹_ℂ`, exchanging `p1Zero` and `p1Inf` and inverting
`scaleP1First c`. -/
def swapP1 (p : P1Point) : P1Point := mkP1 ![p.rep 1, p.rep 0] (swapP1Vec_ne_zero p)

theorem swapP1_involutive (p : P1Point) : swapP1 (swapP1 p) = p := by
  unfold swapP1
  obtain ⟨c, -, hrep⟩ := rep_mkP1_tc ![p.rep 1, p.rep 0] (swapP1Vec_ne_zero p)
  have h0 : (mkP1 ![p.rep 1, p.rep 0] (swapP1Vec_ne_zero p)).rep 0 = c * p.rep 1 := by
    simpa using congrFun hrep 0
  have h1 : (mkP1 ![p.rep 1, p.rep 0] (swapP1Vec_ne_zero p)).rep 1 = c * p.rep 0 := by
    simpa using congrFun hrep 1
  conv_rhs => rw [← p.mk_rep, ← mkP1_def]
  rw [mkP1_eq_iff_cross]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, h0, h1]; ring

theorem swapP1_p1Zero : swapP1 p1Zero = p1Inf := by
  unfold swapP1; obtain ⟨h0, _⟩ := p1_rep_eq_zero_of_p1Zero_tc (rfl : p1Zero = p1Zero)
  rw [p1Inf_def, mkP1_eq_iff_cross]; simp [h0]

theorem swapP1_p1Inf : swapP1 p1Inf = p1Zero := by
  unfold swapP1; obtain ⟨h1, _⟩ := p1_rep_eq_zero_of_p1Inf_tc (rfl : p1Inf = p1Inf)
  rw [p1Zero_def, mkP1_eq_iff_cross]; simp [h1]

private theorem scaleP1Vec_ne_zero_tc {c : ℂ} (hc : c ≠ 0) (p : P1Point) :
    (![c * p.rep 0, p.rep 1] : Fin 2 → ℂ) ≠ 0 := fun h0 ↦ p.rep_ne_zero (funext fun i ↦ by
  fin_cases i <;> [exact (mul_eq_zero.mp (congrFun h0 0)).resolve_left hc; exact congrFun h0 1])

theorem swapP1_scaleP1First {c : ℂ} (hc : c ≠ 0) (p : P1Point) :
    swapP1 (scaleP1First c p) = scaleP1First c⁻¹ (swapP1 p) := by
  have hv := scaleP1Vec_ne_zero_tc hc p
  rw [scaleP1First_of_ne_zero hc p hv,
    scaleP1First_of_ne_zero (inv_ne_zero hc) (swapP1 p) (scaleP1Vec_ne_zero_tc (inv_ne_zero hc) _)]
  unfold swapP1
  obtain ⟨k₁, -, h1⟩ := rep_mkP1_tc ![c * p.rep 0, p.rep 1] hv
  obtain ⟨k₂, -, h2⟩ := rep_mkP1_tc ![p.rep 1, p.rep 0] (swapP1Vec_ne_zero p)
  have ha0 : (mkP1 ![c * p.rep 0, p.rep 1] hv).rep 0 = k₁ * (c * p.rep 0) := by
    simpa using congrFun h1 0
  have ha1 : (mkP1 ![c * p.rep 0, p.rep 1] hv).rep 1 = k₁ * p.rep 1 := by simpa using congrFun h1 1
  have hb0 : (mkP1 ![p.rep 1, p.rep 0] (swapP1Vec_ne_zero p)).rep 0 = k₂ * p.rep 1 := by
    simpa using congrFun h2 0
  have hb1 : (mkP1 ![p.rep 1, p.rep 0] (swapP1Vec_ne_zero p)).rep 1 = k₂ * p.rep 0 := by
    simpa using congrFun h2 1
  rw [mkP1_eq_iff_cross]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, ha0, ha1, hb0, hb1]
  field_simp [hc]

/-- Gluing equivalence relation on `(Bool × ℂ) × ℙ¹_ℂ` defining the Hirzebruch surface
`𝔽_n = ℙ(𝒪 ⊕ 𝒪(n))` via `(false, z, [u : v]) ~ (true, z⁻¹, [u : z^(-n) * v]) =
(true, z⁻¹, [z^n * u : v])` for `z ≠ 0`. -/
def hirzebruchSetoid (n : ℤ) : Setoid ((Bool × ℂ) × P1Point) where
  r a b :=
    (a.1.1 = b.1.1 ∧ a.1.2 = b.1.2 ∧ a.2 = b.2) ∨
      (a.1.1 ≠ b.1.1 ∧ a.1.2 ≠ 0 ∧ b.1.2 = a.1.2⁻¹ ∧ b.2 = scaleP1First (a.1.2 ^ n) a.2)
  iseqv :=
    { refl := fun _ ↦ Or.inl ⟨rfl, rfl, rfl⟩
      symm := fun {a b} h ↦ by
        rcases h with ⟨hb, hz, hp⟩ | ⟨hne, ha0, hbz, hbp⟩
        · exact Or.inl ⟨hb.symm, hz.symm, hp.symm⟩
        · refine Or.inr ⟨hne.symm, hbz ▸ inv_ne_zero ha0, by rw [hbz, inv_inv], ?_⟩
          rw [hbz, hbp, scaleP1First_mul (zpow_ne_zero n (inv_ne_zero ha0)) (zpow_ne_zero n ha0),
            ← mul_zpow, inv_mul_cancel₀ ha0, one_zpow, scaleP1First_one]
      trans := fun {a b c} h₁ h₂ ↦ by
        rcases h₁ with ⟨hb₁, hz₁, hp₁⟩ | ⟨hne₁, ha0, hbz, hbp⟩
        · rcases h₂ with ⟨hb₂, hz₂, hp₂⟩ | ⟨hne₂, hb0, hcz, hcp⟩
          · exact Or.inl ⟨hb₁.trans hb₂, hz₁.trans hz₂, hp₁.trans hp₂⟩
          · exact Or.inr ⟨hb₁ ▸ hne₂, hz₁ ▸ hb0, hz₁ ▸ hcz, hz₁ ▸ hp₁ ▸ hcp⟩
        · rcases h₂ with ⟨hb₂, hz₂, hp₂⟩ | ⟨hne₂, _, hcz, hcp⟩
          · exact Or.inr ⟨hb₂ ▸ hne₁, ha0, hz₂ ▸ hbz, hp₂ ▸ hbp⟩
          · have hbool : a.1.1 = c.1.1 := by
              cases ha : a.1.1 <;> cases hb : b.1.1 <;> cases hc : c.1.1 <;> simp_all
            refine Or.inl ⟨hbool, by rw [hcz, hbz, inv_inv], ?_⟩
            rw [hcp, hbz, hbp, scaleP1First_mul (zpow_ne_zero n (inv_ne_zero ha0))
              (zpow_ne_zero n ha0), ← mul_zpow, inv_mul_cancel₀ ha0, one_zpow, scaleP1First_one] }

/-- The `n`-th Hirzebruch surface `𝔽_n = ℙ(𝒪 ⊕ 𝒪(n))` as a 2-chart projective bundle over `ℙ¹_ℂ`. -/
abbrev HirzebruchSurface (n : ℤ) : Type := Quotient (hirzebruchSetoid n)

/-- Explicit verification that the gluing transition of `HirzebruchSurface n` equates
`(false, z, [u : v])` with `(true, z⁻¹, [u : z^(-n) * v])` for all `z ≠ 0`. -/
theorem hirzebruch_transition_eq (n : ℤ) {z u v : ℂ} (hz : z ≠ 0)
    (huv : (![u, v] : Fin 2 → ℂ) ≠ 0) (huv' : (![u, z ^ (-n) * v] : Fin 2 → ℂ) ≠ 0) :
    Quotient.mk (hirzebruchSetoid n) ((false, z), mkP1 ![u, v] huv) =
      Quotient.mk (hirzebruchSetoid n) ((true, z⁻¹), mkP1 ![u, z ^ (-n) * v] huv') := by
  apply Quotient.sound; refine Or.inr ⟨Bool.false_ne_true, hz, rfl, ?_⟩
  change mkP1 ![u, z ^ (-n) * v] huv' = scaleP1First (z ^ n) (mkP1 ![u, v] huv)
  rw [scaleP1First_of_ne_zero (zpow_ne_zero n hz) _ (scaleP1Vec_ne_zero_tc (zpow_ne_zero n hz) _)]
  obtain ⟨k, -, hrep⟩ := rep_mkP1_tc ![u, v] huv
  have h0 : (mkP1 ![u, v] huv).rep 0 = k * u := by simpa using congrFun hrep 0
  have h1 : (mkP1 ![u, v] huv).rep 1 = k * v := by simpa using congrFun hrep 1
  rw [mkP1_eq_iff_cross]; simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, h0, h1]
  have hzn : z ^ (-n) * z ^ n = 1 := by rw [← zpow_add₀ hz, neg_add_cancel, zpow_zero]
  calc u * (k * v) = u * (k * v) * (z ^ (-n) * z ^ n) := by rw [hzn, mul_one]
    _ = z ^ (-n) * v * (z ^ n * (k * u)) := by ring

/-- Ruling projection `𝔽_n → ℙ¹_ℂ`. -/
def hirzebruchProj {n : ℤ} : HirzebruchSurface n → P1Point :=
  Quotient.lift
    (fun a ↦ if a.1.1 then mkP1 ![1, a.1.2] (mkP1_one_w_ne_zero a.1.2)
      else mkP1 ![a.1.2, 1] (mkP1_z_one_ne_zero a.1.2))
    (fun a b h ↦ by
      rcases h with ⟨hb, hz, _⟩ | ⟨hne, ha0, hbz, _⟩
      · simp [hb, hz]
      · cases ha : a.1.1 <;> cases hb : b.1.1
        · exact (hne (ha.trans hb.symm)).elim
        · simp only [Bool.false_eq_true, ↓reduceIte, hbz, mkP1_eq_iff_cross, Fin.isValue,
            Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]; exact mul_inv_cancel₀ ha0
        · simp only [Bool.false_eq_true, ↓reduceIte, hbz, mkP1_eq_iff_cross, Fin.isValue,
            Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]; exact (mul_inv_cancel₀ ha0).symm
        · exact (hne (ha.trans hb.symm)).elim)

@[simp] theorem hirzebruchProj_mk_false {n : ℤ} (z : ℂ) (p : P1Point) :
    hirzebruchProj (Quotient.mk (hirzebruchSetoid n) ((false, z), p)) =
      mkP1 ![z, 1] (mkP1_z_one_ne_zero z) := by rfl

@[simp] theorem hirzebruchProj_mk_true {n : ℤ} (w : ℂ) (p : P1Point) :
    hirzebruchProj (Quotient.mk (hirzebruchSetoid n) ((true, w), p)) =
      mkP1 ![1, w] (mkP1_one_w_ne_zero w) := by rfl

/-- The `[0 : 1]` section of `HirzebruchSurface n` (self-intersection `-n`). -/
def hirzebruchZeroSection {n : ℤ} (q : P1Point) : HirzebruchSurface n := by
  classical
  exact if q.rep 1 ≠ 0 then Quotient.mk (hirzebruchSetoid n) ((false, q.rep 0 / q.rep 1), p1Zero)
    else Quotient.mk (hirzebruchSetoid n) ((true, 0), p1Zero)

/-- The `[1 : 0]` section of `HirzebruchSurface n` (self-intersection `+n`). -/
def hirzebruchInfSection {n : ℤ} (q : P1Point) : HirzebruchSurface n := by
  classical
  exact if q.rep 1 ≠ 0 then Quotient.mk (hirzebruchSetoid n) ((false, q.rep 0 / q.rep 1), p1Inf)
    else Quotient.mk (hirzebruchSetoid n) ((true, 0), p1Inf)

private theorem mkP1_one_zero_eq_p1Inf : mkP1 ![1, 0] (mkP1_one_w_ne_zero 0) = p1Inf := by
  rw [p1Inf_def, mkP1_eq_iff_cross]; simp

private theorem mkP1_one_zero_rep_one : (mkP1 ![1, 0] (mkP1_one_w_ne_zero 0)).rep 1 = 0 :=
  (p1_rep_eq_zero_of_p1Inf_tc mkP1_one_zero_eq_p1Inf).1

theorem hirzebruchProj_zeroSection {n : ℤ} (q : P1Point) :
    hirzebruchProj (hirzebruchZeroSection (n := n) q) = q := by
  classical
  unfold hirzebruchZeroSection; split_ifs with hq1
  · exact mkP1_rep_div_eq_self hq1
  · exact (eq_p1Inf_of_rep_one_tc (not_not.mp hq1)).symm

theorem hirzebruchProj_infSection {n : ℤ} (q : P1Point) :
    hirzebruchProj (hirzebruchInfSection (n := n) q) = q := by
  classical
  unfold hirzebruchInfSection; split_ifs with hq1
  · exact mkP1_rep_div_eq_self hq1
  · exact (eq_p1Inf_of_rep_one_tc (not_not.mp hq1)).symm

theorem hirzebruchZeroSection_ne_infSection {n : ℤ} (q : P1Point) :
    hirzebruchZeroSection (n := n) q ≠ hirzebruchInfSection (n := n) q := by
  classical
  unfold hirzebruchZeroSection hirzebruchInfSection
  split_ifs with hq1 <;> intro h <;>
    rcases Quotient.exact h with ⟨_, _, hp⟩ | ⟨hne, _, _, _⟩ <;>
    first | exact p1Zero_ne_p1Inf hp | exact hne rfl

/-- Explicit isomorphism `HirzebruchSurface 0 ≃ ℙ¹_ℂ × ℙ¹_ℂ`. -/
def hirzebruchZeroEquivP1ProdP1 : HirzebruchSurface 0 ≃ P1Point × P1Point where
  toFun x := (hirzebruchProj x, Quotient.lift (fun a ↦ a.2) (fun _ _ h ↦ by
    rcases h with ⟨_, _, hp⟩ | ⟨_, _, _, hp⟩
    · exact hp
    · simpa [zpow_zero, scaleP1First_one] using hp.symm) x)
  invFun qp := by
    classical
    exact if qp.1.rep 1 ≠ 0 then
      Quotient.mk (hirzebruchSetoid 0) ((false, qp.1.rep 0 / qp.1.rep 1), qp.2)
    else Quotient.mk (hirzebruchSetoid 0) ((true, 0), qp.2)
  left_inv := Quotient.ind fun a ↦ by
    classical
    rcases a with ⟨⟨b, z⟩, p⟩
    cases b
    · obtain ⟨h1, hr⟩ := mkP1_z_one_rep z
      dsimp only; rw [hirzebruchProj_mk_false]
      simp only [h1, ne_eq, not_false_eq_true, ↓reduceIte, hr]; rfl
    · by_cases hz : z = 0
      · subst hz
        have h1 := mkP1_one_zero_rep_one
        dsimp only; rw [hirzebruchProj_mk_true]
        simp only [h1, ne_eq, not_true_eq_false, ↓reduceIte]; rfl
      · obtain ⟨_, hr⟩ := mkP1_one_w_rep z
        have h1 : (mkP1 ![1, z] (mkP1_one_w_ne_zero z)).rep 1 ≠ 0 := fun h1 ↦ by
          rw [h1, zero_div] at hr; exact hz hr.symm
        have hdiv : (mkP1 ![1, z] (mkP1_one_w_ne_zero z)).rep 0 /
            (mkP1 ![1, z] (mkP1_one_w_ne_zero z)).rep 1 = z⁻¹ := by rw [← inv_div, hr]
        dsimp only; rw [hirzebruchProj_mk_true]
        simp only [h1, ne_eq, not_false_eq_true, ↓reduceIte, hdiv]
        exact Quotient.sound (show (hirzebruchSetoid 0).r _ _ from
          Or.inr ⟨Bool.false_ne_true, inv_ne_zero hz, (inv_inv z).symm,
            by simp [scaleP1First_one]⟩)
  right_inv qp := by
    classical
    rcases qp with ⟨q, p⟩; dsimp only
    split_ifs with hq1
    · exact Prod.ext (mkP1_rep_div_eq_self hq1) rfl
    · exact Prod.ext (eq_p1Inf_of_rep_one_tc (not_not.mp hq1)).symm rfl

/-! ### Section 4: Cocycle-Derived `𝔽₁` and `𝔽₂` Surface Isomorphisms inside `CompactThreefoldX` -/

private def mkOnCurve {C : Set BlowupMTilde} (i : ExtChart) (y : C) (hy : y.1 ∈ extChartOpen i)
    (p : P1Point) : {x : CompactThreefoldX // compactThreefoldProj x ∈ C} :=
  ⟨Quotient.mk compactThreefoldSetoid ⟨i, ⟨y.1, hy⟩, p⟩, by rw [compactThreefoldProj_mk]; exact y.2⟩

private def tcToHirzRaw (C : Set BlowupMTilde) (n : ℤ) (baseEquiv : C ≃ P1Point)
    (iF iT : ExtChart) (cT : ℂ) (a : (i : ExtChart) × (extChartOpen i × P1Point)) :
    HirzebruchSurface n := by
  classical
  exact if ha : a.2.1.1 ∈ C then
    if (baseEquiv ⟨a.2.1.1, ha⟩).rep 1 ≠ 0 then
      Quotient.mk (hirzebruchSetoid n)
        ((false, (baseEquiv ⟨a.2.1.1, ha⟩).rep 0 / (baseEquiv ⟨a.2.1.1, ha⟩).rep 1),
          swapP1 (scaleP1First (extCocycle iF a.1 a.2.1.1) a.2.2))
    else Quotient.mk (hirzebruchSetoid n)
      ((true, 0), scaleP1First cT (swapP1 (scaleP1First (extCocycle iT a.1 a.2.1.1) a.2.2)))
  else Quotient.mk (hirzebruchSetoid n) ((false, 0), p1Zero)

private theorem tcToHirzRaw_wellDef {C : Set BlowupMTilde} {n : ℤ} {baseEquiv : C ≃ P1Point}
    {iF iT : ExtChart} {cT : ℂ}
    (hF : ∀ y : C, (baseEquiv y).rep 1 ≠ 0 → y.1 ∈ extChartOpen iF)
    (hT0 : ∀ y : C, (baseEquiv y).rep 1 = 0 → y.1 ∈ extChartOpen iT)
    (a b : (i : ExtChart) × (extChartOpen i × P1Point)) (h : compactThreefoldSetoid.r a b) :
    tcToHirzRaw C n baseEquiv iF iT cT a = tcToHirzRaw C n baseEquiv iF iT cT b := by
  classical
  rcases a with ⟨ia, ⟨ya, hya⟩, pa⟩; rcases b with ⟨ib, ⟨yb, hyb⟩, pb⟩
  rcases h with ⟨hy, hz⟩; dsimp only at hy hz; subst hy; unfold tcToHirzRaw; dsimp only
  split_ifs with ha hq1
  · have hFy := hF ⟨ya, ha⟩ hq1
    rw [hz, scaleP1First_mul (extCocycle_ne_zero hFy hyb) (extCocycle_ne_zero hyb hya),
      extCocycle_mul hFy hyb hya]
  · have hTy := hT0 ⟨ya, ha⟩ (not_not.mp hq1)
    rw [hz, scaleP1First_mul (extCocycle_ne_zero hTy hyb) (extCocycle_ne_zero hyb hya),
      extCocycle_mul hTy hyb hya]
  · rfl

private def hirzToTcRaw (C : Set BlowupMTilde) (n : ℤ) (baseEquiv : C ≃ P1Point)
    (iF iT : ExtChart) (cT : ℂ)
    (hF : ∀ y : C, (baseEquiv y).rep 1 ≠ 0 → y.1 ∈ extChartOpen iF)
    (hT0 : ∀ y : C, (baseEquiv y).rep 1 = 0 → y.1 ∈ extChartOpen iT)
    (a : (Bool × ℂ) × P1Point) :
    {x : CompactThreefoldX // compactThreefoldProj x ∈ C} := by
  classical
  exact if a.1.1 then
    let y := baseEquiv.symm (mkP1 ![1, a.1.2] (mkP1_one_w_ne_zero a.1.2))
    if hw : a.1.2 = 0 then
      have hq1 : (baseEquiv y).rep 1 = 0 := by
        rw [Equiv.apply_symm_apply, hw]; exact mkP1_one_zero_rep_one
      mkOnCurve iT y (hT0 y hq1) (swapP1 (scaleP1First cT⁻¹ a.2))
    else
      have hq1 : (baseEquiv y).rep 1 ≠ 0 := by
        rw [Equiv.apply_symm_apply]; intro h1
        have hr := (mkP1_one_w_rep a.1.2).2; rw [h1, zero_div] at hr; exact hw hr.symm
      mkOnCurve iF y (hF y hq1) (swapP1 (scaleP1First (a.1.2 ^ n) a.2))
  else
    let y := baseEquiv.symm (mkP1 ![a.1.2, 1] (mkP1_z_one_ne_zero a.1.2))
    have hq1 : (baseEquiv y).rep 1 ≠ 0 := by
      rw [Equiv.apply_symm_apply]; exact (mkP1_z_one_rep a.1.2).1
    mkOnCurve iF y (hF y hq1) (swapP1 a.2)

private theorem hirzToTcRaw_wellDef {C : Set BlowupMTilde} {n : ℤ} {baseEquiv : C ≃ P1Point}
    {iF iT : ExtChart} {cT : ℂ}
    (hF : ∀ y : C, (baseEquiv y).rep 1 ≠ 0 → y.1 ∈ extChartOpen iF)
    (hT0 : ∀ y : C, (baseEquiv y).rep 1 = 0 → y.1 ∈ extChartOpen iT)
    (a b : (Bool × ℂ) × P1Point) (h : (hirzebruchSetoid n).r a b) :
    hirzToTcRaw C n baseEquiv iF iT cT hF hT0 a =
      hirzToTcRaw C n baseEquiv iF iT cT hF hT0 b := by
  classical
  rcases h with ⟨hb, hz, hp⟩ | ⟨hne, ha0, hbz, hbp⟩
  · rcases a with ⟨⟨ba, za⟩, pa⟩; rcases b with ⟨⟨bb, zb⟩, pb⟩
    dsimp only at hb hz hp; subst hb; subst hz; subst hp; rfl
  · have hstep : ∀ (z : ℂ) (hz : z ≠ 0) (p : P1Point),
        let yF := baseEquiv.symm (mkP1 ![z, 1] (mkP1_z_one_ne_zero z))
        let yT := baseEquiv.symm (mkP1 ![1, z⁻¹] (mkP1_one_w_ne_zero z⁻¹))
        have hq1F : (baseEquiv yF).rep 1 ≠ 0 := by
          rw [Equiv.apply_symm_apply]; exact (mkP1_z_one_rep z).1
        have hq1T : (baseEquiv yT).rep 1 ≠ 0 := by
          rw [Equiv.apply_symm_apply]; intro h1
          have hr := (mkP1_one_w_rep z⁻¹).2; rw [h1, zero_div] at hr; exact inv_ne_zero hz hr.symm
        mkOnCurve iF yF (hF yF hq1F) (swapP1 p) = mkOnCurve iF yT (hF yT hq1T)
          (swapP1 (scaleP1First ((z⁻¹) ^ n) (scaleP1First (z ^ n) p))) := by
      intro z hz p yF yT hq1F hq1T
      have hyeq : yF = yT := congrArg baseEquiv.symm
        (by rw [mkP1_eq_iff_cross]; simp [mul_inv_cancel₀ hz])
      apply Subtype.ext; apply Quotient.sound
      refine show compactThreefoldSetoid.r _ _ from
        ⟨by dsimp only [mkOnCurve]; exact congrArg Subtype.val hyeq, ?_⟩
      dsimp only [mkOnCurve]
      rw [extCocycle_self, scaleP1First_one,
        scaleP1First_mul (zpow_ne_zero n (inv_ne_zero hz)) (zpow_ne_zero n hz),
        ← mul_zpow, inv_mul_cancel₀ hz, one_zpow, scaleP1First_one]
    rcases a with ⟨⟨ba, za⟩, pa⟩; rcases b with ⟨⟨bb, zb⟩, pb⟩
    dsimp only at hne ha0 hbz hbp; unfold hirzToTcRaw; cases ba <;> cases bb
    · exact (hne rfl).elim
    · simp only [Bool.false_eq_true, ↓reduceIte, hbz, hbp, inv_ne_zero ha0, ↓reduceDIte]
      exact hstep za ha0 pa
    · have hzb0 : zb ≠ 0 := hbz ▸ inv_ne_zero ha0
      have hza : za = zb⁻¹ := by rw [hbz, inv_inv]
      have hpb : pa = scaleP1First (zb ^ n) pb := by
        rw [hbz, hbp, scaleP1First_mul (zpow_ne_zero n (inv_ne_zero ha0)) (zpow_ne_zero n ha0),
          ← mul_zpow, inv_mul_cancel₀ ha0, one_zpow, scaleP1First_one]
      simp only [Bool.false_eq_true, ↓reduceIte, ha0, ↓reduceDIte]
      rw [hpb]; subst hza; exact (hstep zb hzb0 pb).symm
    · exact (hne rfl).elim

/-- Unified isomorphism between the restriction of `CompactThreefoldX` to a rational curve `C ⊂ M̃`
and `HirzebruchSurface n`, trivialized by `iF` on `U₀ = {q ≠ ∞}` and by `iT` (with scalar `cT`)
at `q = ∞`. Algebraic agreement with `iT` on the overlap follows from `extCocycle` below. -/
private def threefoldOverCurveEquivHirzebruch (C : Set BlowupMTilde) (n : ℤ)
    (baseEquiv : C ≃ P1Point) (iF iT : ExtChart) (cT : ℂ) (hcT : cT ≠ 0)
    (hF : ∀ y : C, (baseEquiv y).rep 1 ≠ 0 → y.1 ∈ extChartOpen iF)
    (hT0 : ∀ y : C, (baseEquiv y).rep 1 = 0 → y.1 ∈ extChartOpen iT) :
    {x : CompactThreefoldX // compactThreefoldProj x ∈ C} ≃ HirzebruchSurface n where
  toFun x := Quotient.liftOn x.1 (tcToHirzRaw C n baseEquiv iF iT cT) (tcToHirzRaw_wellDef hF hT0)
  invFun := Quotient.lift (hirzToTcRaw C n baseEquiv iF iT cT hF hT0) (hirzToTcRaw_wellDef hF hT0)
  left_inv x := by
    classical
    rcases x with ⟨x, hx⟩
    induction x using Quotient.ind with
    | _ a =>
      rcases a with ⟨j, ⟨y, hy⟩, p⟩; rw [compactThreefoldProj_mk] at hx
      change Quotient.lift (hirzToTcRaw C n baseEquiv iF iT cT hF hT0) _
        (tcToHirzRaw C n baseEquiv iF iT cT ⟨j, ⟨y, hy⟩, p⟩) = _
      unfold tcToHirzRaw; simp only [hx, ↓reduceDIte]
      split_ifs with hq1
      · change hirzToTcRaw C n baseEquiv iF iT cT hF hT0 _ = _
        unfold hirzToTcRaw; simp only [Bool.false_eq_true, ↓reduceIte]
        have hyeq : baseEquiv.symm (mkP1 ![(baseEquiv ⟨y, hx⟩).rep 0 / (baseEquiv ⟨y, hx⟩).rep 1, 1]
            (mkP1_z_one_ne_zero _)) = ⟨y, hx⟩ := by
          rw [mkP1_rep_div_eq_self hq1, Equiv.symm_apply_apply]
        have hFy := hF ⟨y, hx⟩ hq1
        apply Subtype.ext; apply Quotient.sound
        refine show compactThreefoldSetoid.r _ _ from ⟨congrArg Subtype.val hyeq, ?_⟩
        dsimp only; rw [congrArg Subtype.val hyeq, swapP1_involutive,
          scaleP1First_mul (extCocycle_ne_zero hy hFy) (extCocycle_ne_zero hFy hy),
          extCocycle_mul_symm hy hFy, scaleP1First_one]
      · change hirzToTcRaw C n baseEquiv iF iT cT hF hT0 _ = _
        unfold hirzToTcRaw; simp only [↓reduceIte, ↓reduceDIte]
        have hyeq : baseEquiv.symm (mkP1 ![1, 0] (mkP1_one_w_ne_zero 0)) = ⟨y, hx⟩ := by
          rw [mkP1_one_zero_eq_p1Inf, ← eq_p1Inf_of_rep_one_tc (not_not.mp hq1),
            Equiv.symm_apply_apply]
        have hTy := hT0 ⟨y, hx⟩ (not_not.mp hq1)
        apply Subtype.ext; apply Quotient.sound
        refine show compactThreefoldSetoid.r _ _ from ⟨congrArg Subtype.val hyeq, ?_⟩
        dsimp only; rw [congrArg Subtype.val hyeq, scaleP1First_mul (inv_ne_zero hcT) hcT,
          inv_mul_cancel₀ hcT, scaleP1First_one, swapP1_involutive,
          scaleP1First_mul (extCocycle_ne_zero hy hTy) (extCocycle_ne_zero hTy hy),
          extCocycle_mul_symm hy hTy, scaleP1First_one]
  right_inv := Quotient.ind fun a ↦ by
    classical
    rcases a with ⟨⟨b, z⟩, p⟩
    change Quotient.liftOn (hirzToTcRaw C n baseEquiv iF iT cT hF hT0 ((b, z), p)).1 _ _ = _
    unfold hirzToTcRaw; cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      let y := baseEquiv.symm (mkP1 ![z, 1] (mkP1_z_one_ne_zero z))
      have hq1 : (baseEquiv y).rep 1 ≠ 0 := by
        rw [Equiv.apply_symm_apply]; exact (mkP1_z_one_rep z).1
      have hdiv : (baseEquiv y).rep 0 / (baseEquiv y).rep 1 = z := by
        rw [Equiv.apply_symm_apply]; exact (mkP1_z_one_rep z).2
      change tcToHirzRaw C n baseEquiv iF iT cT ⟨iF, ⟨y.1, _⟩, swapP1 p⟩ = _
      unfold tcToHirzRaw
      simp only [y.2, ↓reduceDIte, Subtype.coe_eta, hq1, ne_eq, not_false_eq_true, ↓reduceIte,
        hdiv, extCocycle_self, scaleP1First_one, swapP1_involutive]
    · by_cases hz : z = 0
      · subst hz; simp only [↓reduceIte, ↓reduceDIte]
        let y := baseEquiv.symm (mkP1 ![1, 0] (mkP1_one_w_ne_zero 0))
        have hq1 : (baseEquiv y).rep 1 = 0 := by
          rw [Equiv.apply_symm_apply]; exact mkP1_one_zero_rep_one
        change tcToHirzRaw C n baseEquiv iF iT cT ⟨iT, ⟨y.1, _⟩, swapP1 (scaleP1First cT⁻¹ p)⟩ = _
        unfold tcToHirzRaw
        simp only [y.2, ↓reduceDIte, Subtype.coe_eta, hq1, ne_eq, not_true_eq_false, ↓reduceIte,
          extCocycle_self, scaleP1First_one, swapP1_involutive,
          scaleP1First_mul hcT (inv_ne_zero hcT), mul_inv_cancel₀ hcT]
      · simp only [↓reduceIte, hz, ↓reduceDIte]
        let y := baseEquiv.symm (mkP1 ![1, z] (mkP1_one_w_ne_zero z))
        have hqdiv' : (baseEquiv y).rep 1 / (baseEquiv y).rep 0 = z := by
          rw [Equiv.apply_symm_apply]; exact (mkP1_one_w_rep z).2
        have hq1 : (baseEquiv y).rep 1 ≠ 0 := fun h1 ↦ by
          rw [h1, zero_div] at hqdiv'; exact hz hqdiv'.symm
        have hdiv : (baseEquiv y).rep 0 / (baseEquiv y).rep 1 = z⁻¹ := by rw [← inv_div, hqdiv']
        change tcToHirzRaw C n baseEquiv iF iT cT
          ⟨iF, ⟨y.1, _⟩, swapP1 (scaleP1First (z ^ n) p)⟩ = _
        unfold tcToHirzRaw
        simp only [y.2, ↓reduceDIte, Subtype.coe_eta, hq1, ne_eq, not_false_eq_true, ↓reduceIte,
          hdiv, extCocycle_self, scaleP1First_one, swapP1_involutive]
        exact Quotient.sound (show (hirzebruchSetoid n).r _ _ from
          Or.inr ⟨Bool.false_ne_true, inv_ne_zero hz, (inv_inv z).symm, by
            rw [scaleP1First_mul (zpow_ne_zero n (inv_ne_zero hz)) (zpow_ne_zero n hz),
              ← mul_zpow, inv_mul_cancel₀ hz, one_zpow, scaleP1First_one]⟩)

private theorem threefoldOverCurveEquivHirzebruch_props (C : Set BlowupMTilde) (n : ℤ)
    (baseEquiv : C ≃ P1Point) (iF iT : ExtChart) (cT : ℂ) (hcT : cT ≠ 0)
    (hF : ∀ y : C, (baseEquiv y).rep 1 ≠ 0 → y.1 ∈ extChartOpen iF)
    (hT0 : ∀ y : C, (baseEquiv y).rep 1 = 0 → y.1 ∈ extChartOpen iT) :
    let e := threefoldOverCurveEquivHirzebruch C n baseEquiv iF iT cT hcT hF hT0
    (∀ x, hirzebruchProj (e x) = baseEquiv ⟨compactThreefoldProj x.1, x.2⟩) ∧
    (∀ y : C, e ⟨zeroSectionX y.1, by rw [compactThreefoldProj_zeroSectionX]; exact y.2⟩ =
      hirzebruchInfSection (baseEquiv y)) ∧
    (∀ y : C, e ⟨infinitySectionX y.1, by rw [compactThreefoldProj_infinitySectionX]; exact y.2⟩ =
      hirzebruchZeroSection (baseEquiv y)) := by
  intro e
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨x, hx⟩
    induction x using Quotient.ind with
    | _ a =>
      classical
      rcases a with ⟨j, ⟨y, hy⟩, p⟩; rw [compactThreefoldProj_mk] at hx
      change hirzebruchProj (if ha : y ∈ C then _ else _) = baseEquiv ⟨y, hx⟩
      simp only [hx, ↓reduceDIte]
      split_ifs with hq1
      · exact mkP1_rep_div_eq_self hq1
      · exact (eq_p1Inf_of_rep_one_tc (not_not.mp hq1)).symm
  · intro y
    classical
    obtain ⟨j, hj⟩ := extChartOpen_covers y.1
    rw [show (⟨zeroSectionX y.1, by rw [compactThreefoldProj_zeroSectionX]; exact y.2⟩ :
        {x : CompactThreefoldX // compactThreefoldProj x ∈ C}) = mkOnCurve j y hj p1Zero from
      Subtype.ext (zeroSectionX_eq_mk j hj)]
    change (if ha : y.1 ∈ C then _ else _) = hirzebruchInfSection (baseEquiv y)
    unfold hirzebruchInfSection
    simp only [y.2, ↓reduceDIte, scaleP1First_p1Zero, swapP1_p1Zero, scaleP1First_p1Inf]
  · intro y
    classical
    obtain ⟨j, hj⟩ := extChartOpen_covers y.1
    rw [show (⟨infinitySectionX y.1, by rw [compactThreefoldProj_infinitySectionX]; exact y.2⟩ :
        {x : CompactThreefoldX // compactThreefoldProj x ∈ C}) = mkOnCurve j y hj p1Inf from
      Subtype.ext (infinitySectionX_eq_mk j hj)]
    change (if ha : y.1 ∈ C then _ else _) = hirzebruchZeroSection (baseEquiv y)
    unfold hirzebruchZeroSection
    simp only [y.2, ↓reduceDIte, scaleP1First_p1Inf, swapP1_p1Inf, scaleP1First_p1Zero]

/-- Algebraic chart-`iT` transition formula: whenever `extCocycle iT iF y = cT * z^(-n)` on `U_∞`,
`invFun (true, w, p)` equals the uniform chart-`iT` point `⟨iT, y, swapP1 (scaleP1First cT⁻¹ p)⟩`.
-/
private theorem threefoldOverCurveEquivHirzebruch_inv_chartT (C : Set BlowupMTilde) (n : ℤ)
    (baseEquiv : C ≃ P1Point) (iF iT : ExtChart) (cT : ℂ) (hcT : cT ≠ 0)
    (hF : ∀ y : C, (baseEquiv y).rep 1 ≠ 0 → y.1 ∈ extChartOpen iF)
    (hT : ∀ y : C, (baseEquiv y).rep 0 ≠ 0 → y.1 ∈ extChartOpen iT)
    (hcoc : ∀ y : C, (baseEquiv y).rep 0 ≠ 0 → (baseEquiv y).rep 1 ≠ 0 →
      extCocycle iT iF y.1 = cT * ((baseEquiv y).rep 0 / (baseEquiv y).rep 1) ^ (-n))
    (w : ℂ) (p : P1Point) :
    let y := baseEquiv.symm (mkP1 ![1, w] (mkP1_one_w_ne_zero w))
    have hq0 : (baseEquiv y).rep 0 ≠ 0 := by
      rw [Equiv.apply_symm_apply]; exact (mkP1_one_w_rep w).1
    ((threefoldOverCurveEquivHirzebruch C n baseEquiv iF iT cT hcT hF
      (fun y h1 ↦ hT y (p1_rep_fst_ne_zero_tc h1))).symm
        (Quotient.mk (hirzebruchSetoid n) ((true, w), p))).1 =
      Quotient.mk compactThreefoldSetoid
        ⟨iT, ⟨y.1, hT y hq0⟩, swapP1 (scaleP1First cT⁻¹ p)⟩ := by
  intro y hq0
  classical
  change (hirzToTcRaw C n baseEquiv iF iT cT hF _ ((true, w), p)).1 = _
  unfold hirzToTcRaw; simp only [↓reduceIte]
  split_ifs with hw
  · rfl
  · have hqdiv' : (baseEquiv y).rep 1 / (baseEquiv y).rep 0 = w := by
      rw [Equiv.apply_symm_apply]; exact (mkP1_one_w_rep w).2
    have hq1 : (baseEquiv y).rep 1 ≠ 0 := fun h1 ↦ by
      rw [h1, zero_div] at hqdiv'; exact hw hqdiv'.symm
    have hdiv : (baseEquiv y).rep 0 / (baseEquiv y).rep 1 = w⁻¹ := by rw [← inv_div, hqdiv']
    apply Quotient.sound
    exact show compactThreefoldSetoid.r _ _ from ⟨rfl, by
      dsimp only
      rw [hcoc y hq0 hq1, hdiv, inv_zpow, zpow_neg, inv_inv,
        swapP1_scaleP1First (zpow_ne_zero n hw), swapP1_scaleP1First (inv_ne_zero hcT), inv_inv,
        scaleP1First_mul (mul_ne_zero hcT (zpow_ne_zero n hw)) (inv_ne_zero (zpow_ne_zero n hw)),
        mul_assoc, mul_inv_cancel₀ (zpow_ne_zero n hw), mul_one]⟩

private theorem shiftSub_ne_zero (q : P1Point) : (![q.rep 0 - q.rep 1, q.rep 1] : Fin 2 → ℂ) ≠ 0 :=
  fun h0 ↦ q.rep_ne_zero (funext fun i ↦ by
    have h0' : q.rep 0 - q.rep 1 = 0 := by simpa using congrFun h0 0
    have h1' : q.rep 1 = 0 := by simpa using congrFun h0 1
    fin_cases i
    · change q.rep 0 = 0; linear_combination h0' + h1'
    · exact h1')

private theorem shiftAdd_ne_zero (p : P1Point) : (![p.rep 0 + p.rep 1, p.rep 1] : Fin 2 → ℂ) ≠ 0 :=
  fun h0 ↦ p.rep_ne_zero (funext fun i ↦ by
    have h0' : p.rep 0 + p.rep 1 = 0 := by simpa using congrFun h0 0
    have h1' : p.rep 1 = 0 := by simpa using congrFun h0 1
    fin_cases i
    · change p.rep 0 = 0; linear_combination h0' - h1'
    · exact h1')

/-- Base parametrization `mtA0 ≃ ℙ¹_ℂ` via `q ↦ [q₀ - q₁ : q₁]` (shifting `q = 1 ↦ 0`). -/
def mtA0EquivP1 : mtA0 ≃ P1Point where
  toFun y := mkP1 ![y.1.q.rep 0 - y.1.q.rep 1, y.1.q.rep 1] (shiftSub_ne_zero y.1.q)
  invFun p :=
    have hz0 : p1Zero.rep 0 = 0 := (p1_rep_eq_zero_of_p1Zero_tc rfl).1
    ⟨{ t := p1Zero, q := mkP1 ![p.rep 0 + p.rep 1, p.rep 1] (shiftAdd_ne_zero p)
       u := p1Zero, v := p1Zero
       h1 := by change _ = _; simp [hz0]
       h2 := by change _ = _; simp [hz0]
       h3 := by change _ = _; simp [hz0] }, ⟨rfl, rfl, rfl⟩⟩
  left_inv y := by
    apply Subtype.ext; ext1
    · exact y.2.1.symm
    · dsimp only
      obtain ⟨c, -, hrep⟩ := rep_mkP1_tc _ (shiftSub_ne_zero y.1.q)
      have h0 : (mkP1 _ (shiftSub_ne_zero y.1.q)).rep 0 = c * (y.1.q.rep 0 - y.1.q.rep 1) := by
        simpa using congrFun hrep 0
      have h1 : (mkP1 _ (shiftSub_ne_zero y.1.q)).rep 1 = c * y.1.q.rep 1 := by
        simpa using congrFun hrep 1
      conv_rhs => rw [← y.1.q.mk_rep, ← mkP1_def]
      rw [mkP1_eq_iff_cross]; simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        h0, h1]; ring
    · exact y.2.2.1.symm
    · exact y.2.2.2.symm
  right_inv p := by
    dsimp only
    obtain ⟨c, -, hrep⟩ := rep_mkP1_tc _ (shiftAdd_ne_zero p)
    have h0 : (mkP1 _ (shiftAdd_ne_zero p)).rep 0 = c * (p.rep 0 + p.rep 1) := by
      simpa using congrFun hrep 0
    have h1 : (mkP1 _ (shiftAdd_ne_zero p)).rep 1 = c * p.rep 1 := by
      simpa using congrFun hrep 1
    conv_rhs => rw [← p.mk_rep, ← mkP1_def]
    rw [mkP1_eq_iff_cross]; simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      h0, h1]; ring

private theorem mtA0_chart_F (y : mtA0) (h1 : (mtA0EquivP1 y).rep 1 ≠ 0) :
    y.1 ∈ extChartOpen .c10 := by
  obtain ⟨c, -, hrep⟩ := rep_mkP1_tc _ (shiftSub_ne_zero y.1.q)
  have hq1 : y.1.q.rep 1 ≠ 0 := fun h0 ↦ h1 (by simpa [mtA0EquivP1, h0] using congrFun hrep 1)
  simp only [extChartOpen_c10_def, Set.mem_compl_iff, Set.mem_union, not_or]
  exact ⟨⟨⟨⟨fun h ↦ p1Zero_ne_p1Inf (y.2.2.1.symm.trans h.2.1),
    fun h ↦ hq1 (p1_rep_eq_zero_of_p1Inf_tc h.1).1⟩,
    fun h ↦ p1Zero_ne_p1Inf (y.2.1.symm.trans h.1)⟩,
    fun h ↦ p1Zero_ne_p1Inf (y.2.1.symm.trans h.1)⟩,
    fun h ↦ p1Zero_ne_p1Inf (y.2.1.symm.trans h.1)⟩

/-- Chart `.c0` covers `U_∞ = {q ≠ 1}` on `mtA0`. -/
theorem mtA0_chart_T (y : mtA0) (h0 : (mtA0EquivP1 y).rep 0 ≠ 0) :
    y.1 ∈ extChartOpen .c0 := by
  obtain ⟨c, -, hrep⟩ := rep_mkP1_tc _ (shiftSub_ne_zero y.1.q)
  have hsub : y.1.q.rep 0 - y.1.q.rep 1 ≠ 0 := fun hs ↦
    h0 (by simpa [mtA0EquivP1, hs] using congrFun hrep 0)
  simp only [extChartOpen_c0_def, Set.mem_compl_iff, Set.mem_union, not_or]
  exact ⟨⟨fun h ↦ hsub (sub_eq_zero.mpr (p1_rep_eq_of_p1One_tc h.2).1),
    fun h ↦ p1Zero_ne_p1Inf (y.2.2.1.symm.trans h.2.1)⟩,
    fun h ↦ p1Zero_ne_p1Inf (y.2.1.symm.trans h.1)⟩

private theorem mtA0_cocycle (y : mtA0) (_ : (mtA0EquivP1 y).rep 0 ≠ 0)
    (_ : (mtA0EquivP1 y).rep 1 ≠ 0) :
    extCocycle .c0 .c10 y.1 = 1 * ((mtA0EquivP1 y).rep 0 / (mtA0EquivP1 y).rep 1) ^ (-(1 : ℤ)) := by
  obtain ⟨c, hc, hrep⟩ := rep_mkP1_tc _ (shiftSub_ne_zero y.1.q)
  have hr0 : (mtA0EquivP1 y).rep 0 = c * (y.1.q.rep 0 - y.1.q.rep 1) := by
    simpa [mtA0EquivP1] using congrFun hrep 0
  have hr1 : (mtA0EquivP1 y).rep 1 = c * y.1.q.rep 1 := by
    simpa [mtA0EquivP1] using congrFun hrep 1
  rw [extCocycle_c0_c10_apply, hr0, hr1, zpow_neg, zpow_one, one_mul]
  congr 1; exact (mul_div_mul_left _ _ hc).symm

/-- Explicit isomorphism `𝒜₀ = π⁻¹(A₀) ≃ 𝔽₁` derived directly from `extCocycle` on `X`. -/
def surfaceA0EquivHirzebruch1 :
    {x : CompactThreefoldX // compactThreefoldProj x ∈ mtA0} ≃ HirzebruchSurface 1 :=
  threefoldOverCurveEquivHirzebruch mtA0 1 mtA0EquivP1 .c10 .c0 1 one_ne_zero
    mtA0_chart_F (fun y h1 ↦ mtA0_chart_T y (p1_rep_fst_ne_zero_tc h1))

theorem surfaceA0EquivHirzebruch1_props :
    (∀ x, hirzebruchProj (surfaceA0EquivHirzebruch1 x) =
      mtA0EquivP1 ⟨compactThreefoldProj x.1, x.2⟩) ∧
    (∀ y : mtA0, surfaceA0EquivHirzebruch1
        ⟨zeroSectionX y.1, by rw [compactThreefoldProj_zeroSectionX]; exact y.2⟩ =
      hirzebruchInfSection (mtA0EquivP1 y)) ∧
    (∀ y : mtA0, surfaceA0EquivHirzebruch1
        ⟨infinitySectionX y.1, by rw [compactThreefoldProj_infinitySectionX]; exact y.2⟩ =
      hirzebruchZeroSection (mtA0EquivP1 y)) :=
  threefoldOverCurveEquivHirzebruch_props mtA0 1 mtA0EquivP1 .c10 .c0 1 one_ne_zero
    mtA0_chart_F (fun y h1 ↦ mtA0_chart_T y (p1_rep_fst_ne_zero_tc h1))

theorem surfaceA0EquivHirzebruch1_inv_c0 (w : ℂ) (p : P1Point) :
    let y := mtA0EquivP1.symm (mkP1 ![1, w] (mkP1_one_w_ne_zero w))
    have hq0 : (mtA0EquivP1 y).rep 0 ≠ 0 := by
      rw [Equiv.apply_symm_apply]; exact (mkP1_one_w_rep w).1
    (surfaceA0EquivHirzebruch1.symm (Quotient.mk (hirzebruchSetoid 1) ((true, w), p))).1 =
      Quotient.mk compactThreefoldSetoid ⟨.c0, ⟨y.1, mtA0_chart_T y hq0⟩, swapP1 p⟩ := by
  unfold surfaceA0EquivHirzebruch1
  simpa [inv_one, scaleP1First_one] using
    threefoldOverCurveEquivHirzebruch_inv_chartT mtA0 1 mtA0EquivP1 .c10 .c0 1 one_ne_zero
      mtA0_chart_F mtA0_chart_T mtA0_cocycle w p

/-- Base parametrization `mtB01 ≃ ℙ¹_ℂ` via `y ↦ y.v` (with `y.u = y.v` along `B₀¹`). -/
def mtB01EquivP1 : mtB01 ≃ P1Point where
  toFun y := y.1.v
  invFun v :=
    have hz0 : p1Zero.rep 0 = 0 := (p1_rep_eq_zero_of_p1Zero_tc rfl).1
    have hq01 : p1One.rep 0 = p1One.rep 1 := (p1_rep_eq_of_p1One_tc rfl).1
    ⟨{ t := p1Zero, q := p1One, u := v, v := v
       h1 := by change _ = _; simp [hz0, hq01]
       h2 := by change _ = _; simp [hz0, hq01]
       h3 := by change _ = _; rw [hq01] }, ⟨rfl, rfl⟩⟩
  left_inv y := by
    apply Subtype.ext; ext1
    · exact y.2.1.symm
    · exact y.2.2.symm
    · dsimp only
      obtain ⟨hq01, hq0⟩ := p1_rep_eq_of_p1One_tc y.2.2
      have hh3 : y.1.u.rep 0 * y.1.v.rep 1 * y.1.q.rep 0 =
          y.1.v.rep 0 * y.1.u.rep 1 * y.1.q.rep 1 := y.1.h3
      rw [← hq01] at hh3
      have hcr : y.1.v.rep 0 * y.1.u.rep 1 = y.1.v.rep 1 * y.1.u.rep 0 := by
        have h := mul_right_cancel₀ hq0 hh3; linear_combination -h
      conv_lhs => rw [← y.1.v.mk_rep, ← mkP1_def]
      conv_rhs => rw [← y.1.u.mk_rep, ← mkP1_def]
      rw [mkP1_eq_iff_cross]; exact hcr
    · rfl
  right_inv _ := rfl

private theorem mtB01_chart_F (y : mtB01) (h1 : (mtB01EquivP1 y).rep 1 ≠ 0) :
    y.1 ∈ extChartOpen .c10 := by
  simp only [extChartOpen_c10_def, Set.mem_compl_iff, Set.mem_union, not_or]
  exact ⟨⟨⟨⟨fun h ↦ h1 (p1_rep_eq_zero_of_p1Inf_tc h.2.2).1,
    fun h ↦ p1One_ne_p1Inf (y.2.2.symm.trans h.1)⟩,
    fun h ↦ p1Zero_ne_p1Inf (y.2.1.symm.trans h.1)⟩,
    fun h ↦ p1Zero_ne_p1Inf (y.2.1.symm.trans h.1)⟩,
    fun h ↦ p1Zero_ne_p1Inf (y.2.1.symm.trans h.1)⟩

/-- Chart `.c1` covers `U_∞ = {v ≠ 0}` on `mtB01`. -/
theorem mtB01_chart_T (y : mtB01) (h0 : (mtB01EquivP1 y).rep 0 ≠ 0) :
    y.1 ∈ extChartOpen .c1 := by
  simp only [extChartOpen_c1_def, Set.mem_compl_iff, Set.mem_union, not_or]
  exact ⟨⟨fun h ↦ h0 (p1_rep_eq_zero_of_p1Zero_tc h.2.2).1,
    fun h ↦ p1Zero_ne_p1One (h.1.symm.trans y.2.2)⟩,
    fun h ↦ p1One_ne_p1Inf (y.2.2.symm.trans h.1)⟩

private theorem mtB01_cocycle (y : mtB01) (_ : (mtB01EquivP1 y).rep 0 ≠ 0)
    (_ : (mtB01EquivP1 y).rep 1 ≠ 0) :
    extCocycle .c1 .c10 y.1 =
      1 * ((mtB01EquivP1 y).rep 0 / (mtB01EquivP1 y).rep 1) ^ (-(1 : ℤ)) := by
  change y.1.v.rep 1 / y.1.v.rep 0 = 1 * (y.1.v.rep 0 / y.1.v.rep 1) ^ (-(1 : ℤ))
  rw [zpow_neg, zpow_one, one_mul, inv_div]

/-- Explicit isomorphism `π⁻¹(B₀¹) ≃ 𝔽₁` derived directly from `extCocycle` on `X`. -/
def surfaceB01EquivHirzebruch1 :
    {x : CompactThreefoldX // compactThreefoldProj x ∈ mtB01} ≃ HirzebruchSurface 1 :=
  threefoldOverCurveEquivHirzebruch mtB01 1 mtB01EquivP1 .c10 .c1 1 one_ne_zero
    mtB01_chart_F (fun y h1 ↦ mtB01_chart_T y (p1_rep_fst_ne_zero_tc h1))

theorem surfaceB01EquivHirzebruch1_props :
    (∀ x, hirzebruchProj (surfaceB01EquivHirzebruch1 x) =
      mtB01EquivP1 ⟨compactThreefoldProj x.1, x.2⟩) ∧
    (∀ y : mtB01, surfaceB01EquivHirzebruch1
        ⟨zeroSectionX y.1, by rw [compactThreefoldProj_zeroSectionX]; exact y.2⟩ =
      hirzebruchInfSection (mtB01EquivP1 y)) ∧
    (∀ y : mtB01, surfaceB01EquivHirzebruch1
        ⟨infinitySectionX y.1, by rw [compactThreefoldProj_infinitySectionX]; exact y.2⟩ =
      hirzebruchZeroSection (mtB01EquivP1 y)) :=
  threefoldOverCurveEquivHirzebruch_props mtB01 1 mtB01EquivP1 .c10 .c1 1 one_ne_zero
    mtB01_chart_F (fun y h1 ↦ mtB01_chart_T y (p1_rep_fst_ne_zero_tc h1))

theorem surfaceB01EquivHirzebruch1_inv_c1 (w : ℂ) (p : P1Point) :
    let y := mtB01EquivP1.symm (mkP1 ![1, w] (mkP1_one_w_ne_zero w))
    have hq0 : (mtB01EquivP1 y).rep 0 ≠ 0 := by
      rw [Equiv.apply_symm_apply]; exact (mkP1_one_w_rep w).1
    (surfaceB01EquivHirzebruch1.symm (Quotient.mk (hirzebruchSetoid 1) ((true, w), p))).1 =
      Quotient.mk compactThreefoldSetoid ⟨.c1, ⟨y.1, mtB01_chart_T y hq0⟩, swapP1 p⟩ := by
  unfold surfaceB01EquivHirzebruch1
  simpa [inv_one, scaleP1First_one] using
    threefoldOverCurveEquivHirzebruch_inv_chartT mtB01 1 mtB01EquivP1 .c10 .c1 1 one_ne_zero
      mtB01_chart_F mtB01_chart_T mtB01_cocycle w p

/-- Base parametrization `mtBInf0 ≃ ℙ¹_ℂ` via `y ↦ y.v` (with `y.u = p1Inf` along `B_∞⁰`). -/
def mtBInf0EquivP1 : mtBInf0 ≃ P1Point where
  toFun y := y.1.v
  invFun v :=
    have hinf1 : p1Inf.rep 1 = 0 := (p1_rep_eq_zero_of_p1Inf_tc rfl).1
    have hz0 : p1Zero.rep 0 = 0 := (p1_rep_eq_zero_of_p1Zero_tc rfl).1
    ⟨{ t := p1Inf, q := p1Zero, u := p1Inf, v := v
       h1 := by change _ = _; simp [hinf1]
       h2 := by change _ = _; simp [hz0, hinf1]
       h3 := by change _ = _; simp [hz0, hinf1] }, ⟨rfl, rfl⟩⟩
  left_inv y := by
    apply Subtype.ext; ext1
    · exact y.2.1.symm
    · exact y.2.2.symm
    · obtain ⟨ht1, ht0⟩ := p1_rep_eq_zero_of_p1Inf_tc y.2.1
      obtain ⟨_, hq1⟩ := p1_rep_eq_zero_of_p1Zero_tc y.2.2
      have hh1 : y.1.t.rep 0 * y.1.q.rep 1 * y.1.u.rep 1 =
          y.1.t.rep 1 * (y.1.q.rep 0 - y.1.q.rep 1) * y.1.u.rep 0 := y.1.h1
      rw [ht1, zero_mul, zero_mul] at hh1
      exact (eq_p1Inf_of_rep_one_tc ((mul_eq_zero.mp hh1).resolve_left (mul_ne_zero ht0 hq1))).symm
    · rfl
  right_inv _ := rfl

private theorem mtBInf0_chart_F (y : mtBInf0) (h1 : (mtBInf0EquivP1 y).rep 1 ≠ 0) :
    y.1 ∈ extChartOpen .c0 := by
  simp only [extChartOpen_c0_def, Set.mem_compl_iff, Set.mem_union, not_or]
  exact ⟨⟨fun h ↦ p1Zero_ne_p1Inf (h.1.symm.trans y.2.1),
    fun h ↦ p1Zero_ne_p1One (y.2.2.symm.trans h.1)⟩,
    fun h ↦ h1 (p1_rep_eq_zero_of_p1Inf_tc h.2.2).1⟩

/-- Chart `.c1` covers `U_∞ = {v ≠ 0}` on `mtBInf0`. -/
theorem mtBInf0_chart_T (y : mtBInf0) (h0 : (mtBInf0EquivP1 y).rep 0 ≠ 0) :
    y.1 ∈ extChartOpen .c1 := by
  simp only [extChartOpen_c1_def, Set.mem_compl_iff, Set.mem_union, not_or]
  exact ⟨⟨fun h ↦ p1Zero_ne_p1Inf (h.1.symm.trans y.2.1),
    fun h ↦ h0 (p1_rep_eq_zero_of_p1Zero_tc h.2).1⟩,
    fun h ↦ p1Zero_ne_p1Inf (y.2.2.symm.trans h.1)⟩

private theorem mtBInf0_cocycle (y : mtBInf0) (_ : (mtBInf0EquivP1 y).rep 0 ≠ 0)
    (_ : (mtBInf0EquivP1 y).rep 1 ≠ 0) :
    extCocycle .c1 .c0 y.1 =
      (-1) * ((mtBInf0EquivP1 y).rep 0 / (mtBInf0EquivP1 y).rep 1) ^ (-(1 : ℤ)) := by
  obtain ⟨hq0, hq1⟩ := p1_rep_eq_zero_of_p1Zero_tc y.2.2
  change extCocycle .c1 .c0 y.1 = (-1) * (y.1.v.rep 0 / y.1.v.rep 1) ^ (-(1 : ℤ))
  rw [extCocycle_c1_c0_of_q1_ne_zero hq1, hq0, zero_sub, neg_div, div_self hq1,
    zpow_neg, zpow_one, inv_div]; ring

/-- Explicit isomorphism `π⁻¹(B_∞⁰) ≃ 𝔽₁` derived directly from `extCocycle` on `X`. -/
def surfaceBInf0EquivHirzebruch1 :
    {x : CompactThreefoldX // compactThreefoldProj x ∈ mtBInf0} ≃ HirzebruchSurface 1 :=
  threefoldOverCurveEquivHirzebruch mtBInf0 1 mtBInf0EquivP1 .c0 .c1 (-1) (by norm_num)
    mtBInf0_chart_F (fun y h1 ↦ mtBInf0_chart_T y (p1_rep_fst_ne_zero_tc h1))

theorem surfaceBInf0EquivHirzebruch1_props :
    (∀ x, hirzebruchProj (surfaceBInf0EquivHirzebruch1 x) =
      mtBInf0EquivP1 ⟨compactThreefoldProj x.1, x.2⟩) ∧
    (∀ y : mtBInf0, surfaceBInf0EquivHirzebruch1
        ⟨zeroSectionX y.1, by rw [compactThreefoldProj_zeroSectionX]; exact y.2⟩ =
      hirzebruchInfSection (mtBInf0EquivP1 y)) ∧
    (∀ y : mtBInf0, surfaceBInf0EquivHirzebruch1
        ⟨infinitySectionX y.1, by rw [compactThreefoldProj_infinitySectionX]; exact y.2⟩ =
      hirzebruchZeroSection (mtBInf0EquivP1 y)) :=
  threefoldOverCurveEquivHirzebruch_props mtBInf0 1 mtBInf0EquivP1 .c0 .c1 (-1) (by norm_num)
    mtBInf0_chart_F (fun y h1 ↦ mtBInf0_chart_T y (p1_rep_fst_ne_zero_tc h1))

theorem surfaceBInf0EquivHirzebruch1_inv_c1 (w : ℂ) (p : P1Point) :
    let y := mtBInf0EquivP1.symm (mkP1 ![1, w] (mkP1_one_w_ne_zero w))
    have hq0 : (mtBInf0EquivP1 y).rep 0 ≠ 0 := by
      rw [Equiv.apply_symm_apply]; exact (mkP1_one_w_rep w).1
    (surfaceBInf0EquivHirzebruch1.symm (Quotient.mk (hirzebruchSetoid 1) ((true, w), p))).1 =
      Quotient.mk compactThreefoldSetoid
        ⟨.c1, ⟨y.1, mtBInf0_chart_T y hq0⟩, swapP1 (scaleP1First (-1) p)⟩ := by
  unfold surfaceBInf0EquivHirzebruch1
  simpa using
    threefoldOverCurveEquivHirzebruch_inv_chartT mtBInf0 1 mtBInf0EquivP1 .c0 .c1 (-1) (by norm_num)
      mtBInf0_chart_F mtBInf0_chart_T mtBInf0_cocycle w p

/-- Base parametrization `mtBInfInf ≃ ℙ¹_ℂ` via `y ↦ y.u` (with `y.v = p1Inf` along `B_∞^∞`). -/
def mtBInfInfEquivP1 : mtBInfInf ≃ P1Point where
  toFun y := y.1.u
  invFun u :=
    have hinf1 : p1Inf.rep 1 = 0 := (p1_rep_eq_zero_of_p1Inf_tc rfl).1
    ⟨{ t := p1Inf, q := p1Inf, u := u, v := p1Inf
       h1 := by change _ = _; simp [hinf1]
       h2 := by change _ = _; simp [hinf1]
       h3 := by change _ = _; simp [hinf1] }, ⟨rfl, rfl⟩⟩
  left_inv y := by
    apply Subtype.ext; ext1
    · exact y.2.1.symm
    · exact y.2.2.symm
    · rfl
    · obtain ⟨ht1, ht0⟩ := p1_rep_eq_zero_of_p1Inf_tc y.2.1
      obtain ⟨_, hq0⟩ := p1_rep_eq_zero_of_p1Inf_tc y.2.2
      have hh2 : y.1.t.rep 0 * y.1.q.rep 0 * y.1.v.rep 1 =
          y.1.t.rep 1 * (y.1.q.rep 0 - y.1.q.rep 1) * y.1.v.rep 0 := y.1.h2
      rw [ht1, zero_mul, zero_mul] at hh2
      exact (eq_p1Inf_of_rep_one_tc ((mul_eq_zero.mp hh2).resolve_left (mul_ne_zero ht0 hq0))).symm
  right_inv _ := rfl

private theorem mtBInfInf_chart_F (y : mtBInfInf) (h1 : (mtBInfInfEquivP1 y).rep 1 ≠ 0) :
    y.1 ∈ extChartOpen .c0 := by
  simp only [extChartOpen_c0_def, Set.mem_compl_iff, Set.mem_union, not_or]
  exact ⟨⟨fun h ↦ p1Zero_ne_p1Inf (h.1.symm.trans y.2.1),
    fun h ↦ p1One_ne_p1Inf (h.1.symm.trans y.2.2)⟩,
    fun h ↦ h1 (p1_rep_eq_zero_of_p1Inf_tc h.2.1).1⟩

/-- Chart `.c1` covers `U_∞ = {u ≠ 0}` on `mtBInfInf`. -/
theorem mtBInfInf_chart_T (y : mtBInfInf) (h0 : (mtBInfInfEquivP1 y).rep 0 ≠ 0) :
    y.1 ∈ extChartOpen .c1 := by
  simp only [extChartOpen_c1_def, Set.mem_compl_iff, Set.mem_union, not_or]
  exact ⟨⟨fun h ↦ p1Zero_ne_p1Inf (h.1.symm.trans y.2.1),
    fun h ↦ p1Zero_ne_p1Inf (h.1.symm.trans y.2.2)⟩,
    fun h ↦ h0 (p1_rep_eq_zero_of_p1Zero_tc h.2).1⟩

private theorem mtBInfInf_cocycle (y : mtBInfInf) (_ : (mtBInfInfEquivP1 y).rep 0 ≠ 0)
    (_ : (mtBInfInfEquivP1 y).rep 1 ≠ 0) :
    extCocycle .c1 .c0 y.1 =
      1 * ((mtBInfInfEquivP1 y).rep 0 / (mtBInfInfEquivP1 y).rep 1) ^ (-(1 : ℤ)) := by
  obtain ⟨hq1, hq0⟩ := p1_rep_eq_zero_of_p1Inf_tc y.2.2
  change extCocycle .c1 .c0 y.1 = 1 * (y.1.u.rep 0 / y.1.u.rep 1) ^ (-(1 : ℤ))
  rw [extCocycle_c1_c0_of_q1_eq_zero hq1, hq1, sub_zero, div_self hq0, mul_one,
    zpow_neg, zpow_one, inv_div, one_mul]

/-- Explicit isomorphism `π⁻¹(B_∞^∞) ≃ 𝔽₁` derived directly from `extCocycle` on `X`. -/
def surfaceBInfInfEquivHirzebruch1 :
    {x : CompactThreefoldX // compactThreefoldProj x ∈ mtBInfInf} ≃ HirzebruchSurface 1 :=
  threefoldOverCurveEquivHirzebruch mtBInfInf 1 mtBInfInfEquivP1 .c0 .c1 1 one_ne_zero
    mtBInfInf_chart_F (fun y h1 ↦ mtBInfInf_chart_T y (p1_rep_fst_ne_zero_tc h1))

theorem surfaceBInfInfEquivHirzebruch1_props :
    (∀ x, hirzebruchProj (surfaceBInfInfEquivHirzebruch1 x) =
      mtBInfInfEquivP1 ⟨compactThreefoldProj x.1, x.2⟩) ∧
    (∀ y : mtBInfInf, surfaceBInfInfEquivHirzebruch1
        ⟨zeroSectionX y.1, by rw [compactThreefoldProj_zeroSectionX]; exact y.2⟩ =
      hirzebruchInfSection (mtBInfInfEquivP1 y)) ∧
    (∀ y : mtBInfInf, surfaceBInfInfEquivHirzebruch1
        ⟨infinitySectionX y.1, by rw [compactThreefoldProj_infinitySectionX]; exact y.2⟩ =
      hirzebruchZeroSection (mtBInfInfEquivP1 y)) :=
  threefoldOverCurveEquivHirzebruch_props mtBInfInf 1 mtBInfInfEquivP1 .c0 .c1 1 one_ne_zero
    mtBInfInf_chart_F (fun y h1 ↦ mtBInfInf_chart_T y (p1_rep_fst_ne_zero_tc h1))

theorem surfaceBInfInfEquivHirzebruch1_inv_c1 (w : ℂ) (p : P1Point) :
    let y := mtBInfInfEquivP1.symm (mkP1 ![1, w] (mkP1_one_w_ne_zero w))
    have hq0 : (mtBInfInfEquivP1 y).rep 0 ≠ 0 := by
      rw [Equiv.apply_symm_apply]; exact (mkP1_one_w_rep w).1
    (surfaceBInfInfEquivHirzebruch1.symm (Quotient.mk (hirzebruchSetoid 1) ((true, w), p))).1 =
      Quotient.mk compactThreefoldSetoid ⟨.c1, ⟨y.1, mtBInfInf_chart_T y hq0⟩, swapP1 p⟩ := by
  unfold surfaceBInfInfEquivHirzebruch1
  simpa [inv_one, scaleP1First_one] using
    threefoldOverCurveEquivHirzebruch_inv_chartT mtBInfInf 1 mtBInfInfEquivP1 .c0 .c1 1 one_ne_zero
      mtBInfInf_chart_F mtBInfInf_chart_T mtBInfInf_cocycle w p

/-- Generic fiber `t = t₀ ∈ ℂˣ` inside `M̃ = BlowupMTilde`. -/
def mtGenericT (t₀ : ℂˣ) : Set BlowupMTilde :=
  {y | y.t = mkP1 ![t₀.1, 1] (mkP1_z_one_ne_zero t₀.1)}

theorem mtGenericT_def (t₀ : ℂˣ) :
    mtGenericT t₀ = {y | y.t = mkP1 ![t₀.1, 1] (mkP1_z_one_ne_zero t₀.1)} := by rfl

private theorem mtGenericT_t_ne_zero_inf {t₀ : ℂˣ} {y : BlowupMTilde} (hy : y ∈ mtGenericT t₀) :
    y.t ≠ p1Zero ∧ y.t ≠ p1Inf := by
  refine ⟨fun h0 ↦ ?_, fun hinf ↦ ?_⟩
  · have h := hy.symm.trans h0
    rw [p1Zero_def, mkP1_eq_iff_cross] at h; simp at h
  · have h := hy.symm.trans hinf
    rw [p1Inf_def, mkP1_eq_iff_cross] at h; norm_num at h

private theorem genToVec_ne_zero (q : P1Point) : (![q.rep 1, q.rep 0 - q.rep 1] : Fin 2 → ℂ) ≠ 0 :=
  fun h0 ↦ q.rep_ne_zero (funext fun i ↦ by
    have h0' : q.rep 1 = 0 := by simpa using congrFun h0 0
    have h1' : q.rep 0 - q.rep 1 = 0 := by simpa using congrFun h0 1
    fin_cases i
    · change q.rep 0 = 0; linear_combination h0' + h1'
    · exact h0')

private theorem genQVec_ne_zero (p : P1Point) : (![p.rep 0 + p.rep 1, p.rep 0] : Fin 2 → ℂ) ≠ 0 :=
  fun h0 ↦ p.rep_ne_zero (funext fun i ↦ by
    have h0' : p.rep 0 + p.rep 1 = 0 := by simpa using congrFun h0 0
    have h1' : p.rep 0 = 0 := by simpa using congrFun h0 1
    fin_cases i
    · exact h1'
    · change p.rep 1 = 0; linear_combination h0' - h1')

private theorem genUVec_ne_zero (t₀ : ℂˣ) (p : P1Point) :
    (![t₀.1 * p.rep 0, p.rep 1] : Fin 2 → ℂ) ≠ 0 :=
  fun h0 ↦ p.rep_ne_zero (funext fun i ↦ by
    have h0' : t₀.1 * p.rep 0 = 0 := by simpa using congrFun h0 0
    have h1' : p.rep 1 = 0 := by simpa using congrFun h0 1
    fin_cases i
    · exact (mul_eq_zero.mp h0').resolve_left t₀.ne_zero
    · exact h1')

private theorem genVVec_ne_zero (t₀ : ℂˣ) (p : P1Point) :
    (![t₀.1 * (p.rep 0 + p.rep 1), p.rep 1] : Fin 2 → ℂ) ≠ 0 :=
  fun h0 ↦ p.rep_ne_zero (funext fun i ↦ by
    have h0' : t₀.1 * (p.rep 0 + p.rep 1) = 0 := by simpa using congrFun h0 0
    have h1' : p.rep 1 = 0 := by simpa using congrFun h0 1
    have hsum : p.rep 0 + p.rep 1 = 0 := (mul_eq_zero.mp h0').resolve_left t₀.ne_zero
    fin_cases i
    · change p.rep 0 = 0; linear_combination hsum - h1'
    · exact h1')

/-- Base parametrization `mtGenericT t₀ ≃ ℙ¹_ℂ` via `q ↦ [q₁ : q₀ - q₁]` (sending `q = ∞ ↦ 0` and
`q = 1 ↦ ∞`). -/
def mtGenericTEquivP1 (t₀ : ℂˣ) : mtGenericT t₀ ≃ P1Point where
  toFun y := mkP1 ![y.1.q.rep 1, y.1.q.rep 0 - y.1.q.rep 1] (genToVec_ne_zero y.1.q)
  invFun p :=
    ⟨{ t := mkP1 ![t₀.1, 1] (mkP1_z_one_ne_zero t₀.1)
       q := mkP1 ![p.rep 0 + p.rep 1, p.rep 0] (genQVec_ne_zero p)
       u := mkP1 ![t₀.1 * p.rep 0, p.rep 1] (genUVec_ne_zero t₀ p)
       v := mkP1 ![t₀.1 * (p.rep 0 + p.rep 1), p.rep 1] (genVVec_ne_zero t₀ p)
       h1 := by rw [incM1_mk]; simp; ring
       h2 := by rw [incM2_mk]; simp; ring
       h3 := by rw [incABC_mk]; simp; ring }, rfl⟩
  left_inv y := by
    apply Subtype.ext
    obtain ⟨c, -, hrep⟩ := rep_mkP1_tc _ (genToVec_ne_zero y.1.q)
    have h0 : (mkP1 _ (genToVec_ne_zero y.1.q)).rep 0 = c * y.1.q.rep 1 := by
      simpa using congrFun hrep 0
    have h1 : (mkP1 _ (genToVec_ne_zero y.1.q)).rep 1 = c * (y.1.q.rep 0 - y.1.q.rep 1) := by
      simpa using congrFun hrep 1
    obtain ⟨ct, hct, htrep⟩ := rep_mkP1_tc ![t₀.1, 1] (mkP1_z_one_ne_zero t₀.1)
    have ht0 : y.1.t.rep 0 = ct * t₀.1 := by rw [y.2]; simpa using congrFun htrep 0
    have ht1 : y.1.t.rep 1 = ct := by rw [y.2]; simpa using congrFun htrep 1
    ext1
    · exact y.2.symm
    · dsimp only
      conv_rhs => rw [← y.1.q.mk_rep, ← mkP1_def]
      rw [mkP1_eq_iff_cross]; simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        h0, h1]; ring
    · dsimp only
      conv_rhs => rw [← y.1.u.mk_rep, ← mkP1_def]
      rw [mkP1_eq_iff_cross]; simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        h0, h1]
      have hh1 : y.1.t.rep 0 * y.1.q.rep 1 * y.1.u.rep 1 =
          y.1.t.rep 1 * (y.1.q.rep 0 - y.1.q.rep 1) * y.1.u.rep 0 := y.1.h1
      rw [ht0, ht1] at hh1
      have hh1' : t₀.1 * y.1.q.rep 1 * y.1.u.rep 1 =
          (y.1.q.rep 0 - y.1.q.rep 1) * y.1.u.rep 0 :=
        mul_left_cancel₀ hct (by linear_combination hh1)
      linear_combination c * hh1'
    · dsimp only
      conv_rhs => rw [← y.1.v.mk_rep, ← mkP1_def]
      rw [mkP1_eq_iff_cross]; simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        h0, h1]
      have hh2 : y.1.t.rep 0 * y.1.q.rep 0 * y.1.v.rep 1 =
          y.1.t.rep 1 * (y.1.q.rep 0 - y.1.q.rep 1) * y.1.v.rep 0 := y.1.h2
      rw [ht0, ht1] at hh2
      have hh2' : t₀.1 * y.1.q.rep 0 * y.1.v.rep 1 =
          (y.1.q.rep 0 - y.1.q.rep 1) * y.1.v.rep 0 :=
        mul_left_cancel₀ hct (by linear_combination hh2)
      linear_combination c * hh2'
  right_inv p := by
    dsimp only
    obtain ⟨c, -, hrep⟩ := rep_mkP1_tc _ (genQVec_ne_zero p)
    have h0 : (mkP1 _ (genQVec_ne_zero p)).rep 0 = c * (p.rep 0 + p.rep 1) := by
      simpa using congrFun hrep 0
    have h1 : (mkP1 _ (genQVec_ne_zero p)).rep 1 = c * p.rep 0 := by
      simpa using congrFun hrep 1
    conv_rhs => rw [← p.mk_rep, ← mkP1_def]
    rw [mkP1_eq_iff_cross]; simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      h0, h1]; ring

private theorem mtGenericT_mem_c0 {t₀ : ℂˣ} (y : mtGenericT t₀)
    (h1 : (mtGenericTEquivP1 t₀ y).rep 1 ≠ 0) : y.1 ∈ extChartOpen .c0 := by
  obtain ⟨ht0, htinf⟩ := mtGenericT_t_ne_zero_inf y.2
  obtain ⟨c, -, hrep⟩ := rep_mkP1_tc _ (genToVec_ne_zero y.1.q)
  have hsub : y.1.q.rep 0 - y.1.q.rep 1 ≠ 0 := fun hs ↦
    h1 (by simpa [mtGenericTEquivP1, hs] using congrFun hrep 1)
  simp only [extChartOpen_c0_def, Set.mem_compl_iff, Set.mem_union, not_or]
  exact ⟨⟨fun h ↦ ht0 h.1, fun h ↦ hsub (sub_eq_zero.mpr (p1_rep_eq_of_p1One_tc h.1).1)⟩,
    fun h ↦ htinf h.1⟩

private theorem mtGenericT_mem_c1_of_not_c0 {t₀ : ℂˣ} (y : mtGenericT t₀)
    (h1 : (mtGenericTEquivP1 t₀ y).rep 1 = 0) : y.1 ∈ extChartOpen .c1 := by
  obtain ⟨ht0, _⟩ := mtGenericT_t_ne_zero_inf y.2
  obtain ⟨c, hc, hrep⟩ := rep_mkP1_tc _ (genToVec_ne_zero y.1.q)
  have h1' : (mkP1 _ (genToVec_ne_zero y.1.q)).rep 1 = 0 := h1
  have hmul : c * (y.1.q.rep 0 - y.1.q.rep 1) = 0 := by simpa [h1'] using (congrFun hrep 1).symm
  have hq1 : y.1.q = p1One :=
    eq_p1One_of_rep_eq_tc (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hc))
  simp only [extChartOpen_c1_def, Set.mem_compl_iff, Set.mem_union, not_or]
  exact ⟨⟨fun h ↦ ht0 h.1, fun h ↦ p1Zero_ne_p1One (h.1.symm.trans hq1)⟩,
    fun h ↦ p1One_ne_p1Inf (hq1.symm.trans h.1)⟩

/-- Chart `.c1` covers all points `w ≠ -1` (`q ≠ 0, ∞`) on the generic fiber `mtGenericT t₀`. -/
theorem mtGenericT_mem_c1_of_w {t₀ : ℂˣ} {w : ℂ} (hw : w ≠ -1) :
    ((mtGenericTEquivP1 t₀).symm (mkP1 ![1, w] (mkP1_one_w_ne_zero w))).1 ∈ extChartOpen .c1 := by
  let p := mkP1 ![1, w] (mkP1_one_w_ne_zero w)
  let y := (mtGenericTEquivP1 t₀).symm p
  obtain ⟨ht0, _⟩ := mtGenericT_t_ne_zero_inf y.2
  obtain ⟨c, hc, hrep⟩ := rep_mkP1_tc ![1, w] (mkP1_one_w_ne_zero w)
  have hr0 : p.rep 0 = c := by simpa using congrFun hrep 0
  have hr1 : p.rep 1 = c * w := by simpa using congrFun hrep 1
  simp only [extChartOpen_c1_def, Set.mem_compl_iff, Set.mem_union, not_or]
  refine ⟨⟨fun h ↦ ht0 h.1, fun h ↦ ?_⟩, fun h ↦ ?_⟩
  · have hq0 : mkP1 ![p.rep 0 + p.rep 1, p.rep 0] (genQVec_ne_zero p) = p1Zero := h.1
    rw [p1Zero_def, mkP1_eq_iff_cross] at hq0
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, hr0, hr1, mul_one,
      mul_zero] at hq0
    have h1w : 1 + w = 0 :=
      (mul_eq_zero.mp (show c * (1 + w) = 0 by linear_combination hq0)).resolve_left hc
    exact hw (by linear_combination h1w)
  · have hqinf : mkP1 ![p.rep 0 + p.rep 1, p.rep 0] (genQVec_ne_zero p) = p1Inf := h.1
    rw [p1Inf_def, mkP1_eq_iff_cross] at hqinf
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, hr0, mul_zero,
      mul_one] at hqinf
    exact hc hqinf.symm

private theorem mtGenericT_cocycle_w {t₀ : ℂˣ} {w : ℂ} (hw1 : w ≠ -1) :
    let y := (mtGenericTEquivP1 t₀).symm (mkP1 ![1, w] (mkP1_one_w_ne_zero w))
    extCocycle .c1 .c0 y.1 = w ^ 2 / ((w + 1) * t₀.1) := by
  let p := mkP1 ![1, w] (mkP1_one_w_ne_zero w)
  let y := (mtGenericTEquivP1 t₀).symm p
  obtain ⟨c, hc, hrep⟩ := rep_mkP1_tc ![1, w] (mkP1_one_w_ne_zero w)
  have hr0 : p.rep 0 = c := by simpa using congrFun hrep 0
  have hr1 : p.rep 1 = c * w := by simpa using congrFun hrep 1
  obtain ⟨cq, hcq, hqrep⟩ := rep_mkP1_tc _ (genQVec_ne_zero p)
  have hq0 : y.1.q.rep 0 = cq * (c * (w + 1)) := by
    calc y.1.q.rep 0 = cq * (p.rep 0 + p.rep 1) := by
          change (mkP1 _ (genQVec_ne_zero p)).rep 0 = _; simpa using congrFun hqrep 0
      _ = cq * (c * (w + 1)) := by rw [hr0, hr1]; ring
  have hq1 : y.1.q.rep 1 = cq * c := by
    calc y.1.q.rep 1 = cq * p.rep 0 := by
          change (mkP1 _ (genQVec_ne_zero p)).rep 1 = _; simpa using congrFun hqrep 1
      _ = cq * c := by rw [hr0]
  obtain ⟨cv, hcv, hvrep⟩ := rep_mkP1_tc _ (genVVec_ne_zero t₀ p)
  have hv0 : y.1.v.rep 0 = cv * (t₀.1 * (c * (w + 1))) := by
    calc y.1.v.rep 0 = cv * (t₀.1 * (p.rep 0 + p.rep 1)) := by
          change (mkP1 _ (genVVec_ne_zero t₀ p)).rep 0 = _; simpa using congrFun hvrep 0
      _ = cv * (t₀.1 * (c * (w + 1))) := by rw [hr0, hr1]; ring
  have hv1 : y.1.v.rep 1 = cv * (c * w) := by
    calc y.1.v.rep 1 = cv * p.rep 1 := by
          change (mkP1 _ (genVVec_ne_zero t₀ p)).rep 1 = _; simpa using congrFun hvrep 1
      _ = cv * (c * w) := by rw [hr1]
  have hq1ne : y.1.q.rep 1 ≠ 0 := by rw [hq1]; exact mul_ne_zero hcq hc
  have hw1' : w + 1 ≠ 0 := fun h ↦ hw1 (by linear_combination h)
  change extCocycle .c1 .c0 y.1 = _
  rw [extCocycle_c1_c0_of_q1_ne_zero hq1ne, hq0, hq1, hv0, hv1]
  field_simp [hcv, hcq, hc, t₀.ne_zero, hw1']; ring

/-- Explicit isomorphism `π⁻¹(t = t₀) ≃ 𝔽₂` for every generic fiber `t₀ ∈ ℂˣ`, derived directly
from `extCocycle` on `CompactThreefoldX`. -/
def surfaceGenericTEquivHirzebruch2 (t₀ : ℂˣ) :
    {x : CompactThreefoldX // compactThreefoldProj x ∈ mtGenericT t₀} ≃ HirzebruchSurface 2 :=
  threefoldOverCurveEquivHirzebruch (mtGenericT t₀) 2 (mtGenericTEquivP1 t₀) .c0 .c1 t₀.1⁻¹
    (inv_ne_zero t₀.ne_zero) mtGenericT_mem_c0 mtGenericT_mem_c1_of_not_c0

theorem surfaceGenericTEquivHirzebruch2_props (t₀ : ℂˣ) :
    (∀ x, hirzebruchProj (surfaceGenericTEquivHirzebruch2 t₀ x) =
      mtGenericTEquivP1 t₀ ⟨compactThreefoldProj x.1, x.2⟩) ∧
    (∀ y : mtGenericT t₀, surfaceGenericTEquivHirzebruch2 t₀
        ⟨zeroSectionX y.1, by rw [compactThreefoldProj_zeroSectionX]; exact y.2⟩ =
      hirzebruchInfSection (mtGenericTEquivP1 t₀ y)) ∧
    (∀ y : mtGenericT t₀, surfaceGenericTEquivHirzebruch2 t₀
        ⟨infinitySectionX y.1, by rw [compactThreefoldProj_infinitySectionX]; exact y.2⟩ =
      hirzebruchZeroSection (mtGenericTEquivP1 t₀ y)) :=
  threefoldOverCurveEquivHirzebruch_props (mtGenericT t₀) 2 (mtGenericTEquivP1 t₀) .c0 .c1 t₀.1⁻¹
    (inv_ne_zero t₀.ne_zero) mtGenericT_mem_c0 mtGenericT_mem_c1_of_not_c0

/-- Algebraic continuity across `q = 1` (`w = 0`): on the entire affine chart `w ≠ -1` (`q ≠ 0, ∞`)
of `𝔽₂`, the inverse of `surfaceGenericTEquivHirzebruch2 t₀` is given uniformly in chart `.c1` by
`((w + 1) * t₀)⁻¹`, specializing continuously to `t₀⁻¹` at `w = 0`. -/
theorem surfaceGenericTEquivHirzebruch2_inv_c1_formula (t₀ : ℂˣ) {w : ℂ} (hw : w ≠ -1)
    (p : P1Point) :
    let y := (mtGenericTEquivP1 t₀).symm (mkP1 ![1, w] (mkP1_one_w_ne_zero w))
    ((surfaceGenericTEquivHirzebruch2 t₀).symm
      (Quotient.mk (hirzebruchSetoid 2) ((true, w), p))).1 =
      Quotient.mk compactThreefoldSetoid
        ⟨.c1, ⟨y.1, mtGenericT_mem_c1_of_w hw⟩,
          scaleP1First (((w + 1) * t₀.1)⁻¹) (swapP1 p)⟩ := by
  intro y
  classical
  change (hirzToTcRaw (mtGenericT t₀) 2 (mtGenericTEquivP1 t₀) .c0 .c1 t₀.1⁻¹ _ _
    ((true, w), p)).1 = _
  unfold hirzToTcRaw; simp only [↓reduceIte]
  split_ifs with hw0
  · subst hw0; apply Quotient.sound
    exact show compactThreefoldSetoid.r _ _ from ⟨rfl, by
      dsimp only
      rw [extCocycle_self, scaleP1First_one, inv_inv, swapP1_scaleP1First t₀.ne_zero, zero_add,
        one_mul]⟩
  · have hw1' : w + 1 ≠ 0 := fun h ↦ hw (by linear_combination h)
    apply Quotient.sound
    exact show compactThreefoldSetoid.r _ _ from ⟨rfl, by
      dsimp only
      rw [mtGenericT_cocycle_w hw, zpow_two, swapP1_scaleP1First (mul_ne_zero hw0 hw0),
        scaleP1First_mul (div_ne_zero (pow_ne_zero 2 hw0) (mul_ne_zero hw1' t₀.ne_zero))
          (inv_ne_zero (mul_ne_zero hw0 hw0))]
      congr 1; field_simp [hw0, hw1', t₀.ne_zero]⟩

end

end Papers.arxiv_2511_04561
