module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Fuchs, Alexandre Kirillov,
   "Representations of the group of two-diagonal triangular matrices", arXiv:2507.03769,
   https://arxiv.org/abs/2507.03769v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_03769.ModelCarrier
public import Papers.arxiv_2507_03769.OrbitClassification

import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Geometric and Direct-Sum Models of the Two-Diagonal Group

This module completes Section 5 of Fuchs and Kirillov's construction of a model for the
two-diagonal upper-unitriangular group `TwoDiagonalGroup n Fq = TD_n(Fq)` over a finite field `Fq`
under standard Lean axioms:

1. **Blockwise characterization of `coadjointXShift` and fiber character sums**: proves that for
   every `y : Fin (n - 1) → Fq` and `α : Fin n → Fq`, `coadjointXShift α y = 0` holds if and only
   if `blockOrbitAlphaCondition (yZeroComposition y) y α r` holds on every block `r` of
   `yZeroComposition y`, and identifies `flockOrbitCharTerm e y α β` with the sum of
   `(orbitRep e Ω).character (elem α β)` over the coadjoint-orbit fiber `orbitYCoord Ω = y`.
2. **Per-flock and per-container character decomposition**: proves that for every nontrivial sparse
   subset `I` (`I ≠ ∅`, `I ≠ {⟨0, hn⟩}`), the sum of induced characters `(mClassIndFDRep hn e c)`
   over conjugacy classes `c ⊆ C(I)` equals the sum of `(orbitRep e Ω).character` over all
   coadjoint orbits `Ω` whose ordered partition `orbitComposition Ω` belongs to the corresponding
   flock `(flockContainerEquiv hn).symm ⟨I, hI⟩`, while the containers `C(∅)` and `C({0})` together
   account for all `1`-dimensional representations (`orbitComposition Ω = Composition.ones n`).
3. **Global character identity, equivalences, and main Model Theorems**: proves that the characters
   of `twoDiagonalModelRep hn e`, `twoDiagonalModelFDRep hn e`, and the geometric twisted-function
   representation `twoDiagonalTwistedModelRep hn e` on `mSet n Fq → ℂ` equal the sum of all
   coadjoint-orbit characters `∑ Ω : CoadjointOrbit n Fq, (orbitRep e Ω).character`, deduces
   `IsModel (twoDiagonalModelRep hn e)`, `IsFDModel (twoDiagonalModelFDRep hn e)`, and
   `IsModel (twoDiagonalTwistedModelRep hn e)` for every nontrivial additive character `e ≠ 1`,
   establishes the dimension identity `|mSet n Fq| = ∑ Ω, dim(π_Ω)`, specializes in characteristic
   `2` to the involution set `{g | g ^ 2 = 1}`, and provides concrete non-abelian intended-domain
   instantiations (`n = 6` over `ZMod 2` and `n = 7` over `ZMod 3`).

## Main declarations (in namespace `Papers.arxiv_2507_03769`)

- `coadjointXShift_eq_zero_iff_blockOrbitAlphaCondition`,
  `sum_orbitRep_character_symm_eq_flockTerm`, `sum_orbitRep_character_fiber_eq_flockTerm`
- `sum_mClassIndFDRep_character_nontrivial_eq_sum_flock`,
  `sum_mClassIndFDRep_character_trivial_eq_sum_ones`
- `character_twoDiagonalModelRep_eq_sum_orbitRep`,
  `character_twoDiagonalModelFDRep_eq_sum_orbitRep`,
  `character_twoDiagonalTwistedModelRep_eq_sum_orbitRep`
- `nonempty_equiv_twoDiagonalModelRep_piRep_orbitRep`,
  `nonempty_equiv_twoDiagonalTwistedModelRep_piRep_orbitRep`,
  `nonempty_equiv_twoDiagonalTwistedModelRep_piRep_orbitPiTensorRep`
- `isModel_twoDiagonalModelRep`, `isFDModel_twoDiagonalModelFDRep`,
  `isModel_twoDiagonalTwistedModelRep`, `isModel_twoDiagonalCanonicalTwistedRep`,
  `card_mSet_eq_sum_finrank_orbitRep`, `twoDiagonalTwistedModelRep_charTwo_carrier_eq_involutions`,
  `intendedDomain_model_zmod2_n6`, `intendedDomain_model_zmod3_n7`

## Source correspondence

- `twodiagonal5new.tex` (`arXiv:2507.03769v1`):
  - Section 5.1, lines 1149–1163: `isModel_twoDiagonalTwistedModelRep`,
    `twoDiagonalTwistedModelRep_charTwo_carrier_eq_involutions`.
  - Section 5.4, lines 1752–1899, eq. (11): `coadjointXShift_eq_zero_iff_blockOrbitAlphaCondition`,
    `sum_orbitRep_character_fiber_eq_flockTerm`.
  - Section 5.5, lines 1900–1937, eqs. (10)–(13):
    `sum_mClassIndFDRep_character_nontrivial_eq_sum_flock`,
    `sum_mClassIndFDRep_character_trivial_eq_sum_ones`,
    `character_twoDiagonalModelRep_eq_sum_orbitRep`, `isModel_twoDiagonalModelRep`,
    `isFDModel_twoDiagonalModelFDRep`.

## Formalization Notes

None in the material formalized in this module.
-/

public section

namespace Papers.arxiv_2507_03769

/-! ### 1. Blockwise `coadjointXShift` Characterization and Orbit-Fiber Character Sums -/

private lemma coadjointXShift_block_slice_eval {n : ℕ} {K : Type*} [CommRing K]
    (y : Fin (n - 1) → K) (α : Fin n → K) (r : Fin (yZeroComposition y).length) :
    let P := yZeroComposition y
    (fun k ↦ coadjointXShift α y (P.embedding r k)) =
      coadjointXShift (fun k ↦ α (P.embedding r k)) (fun j ↦ y (blockBetaIndex P r j)) := by
  intro P
  have hbd : ∀ j : Fin (n - 1),
      (⟨j.1 + 1, by omega⟩ : Fin (n + 1)) ∈ (compositionEquiv n P).boundaries →
        yCoord (dualElem (0 : Fin n → K) y) j = 0 := fun j hj ↦ by
    rw [yCoord_dualElem]; exact (mem_boundaries_yZeroComposition_iff y j).mp hj
  ext k; have hk := congrFun (congrArg xCoord (blockDualSlice_coadjointRep hbd (elem α 0) r)) k
  simpa only [coadjointRep_elem_dualElem, xCoord_dualElem, Pi.zero_apply, zero_sub,
    blockProjHom_apply, alphaCoord_elem, blockDualSlice_def, yCoord_dualElem, neg_inj] using hk

/-- Over any field `Fq`, `coadjointXShift α y = 0` holds if and only if
  `blockOrbitAlphaCondition (yZeroComposition y) y α r` holds on every block `r` of
  `yZeroComposition y`. -/
theorem coadjointXShift_eq_zero_iff_blockOrbitAlphaCondition {n : ℕ} {Fq : Type*} [Field Fq]
    (y : Fin (n - 1) → Fq) (α : Fin n → Fq) :
    coadjointXShift α y = 0 ↔
      ∀ r : Fin (yZeroComposition y).length,
        blockOrbitAlphaCondition (yZeroComposition y) y α r := by
  let P := yZeroComposition y
  have hblk_zero : coadjointXShift α y = 0 ↔
      ∀ r : Fin P.length,
        coadjointXShift (fun k ↦ α (P.embedding r k)) (fun j ↦ y (blockBetaIndex P r j)) = 0 := by
    refine ⟨fun h r ↦ by rw [← coadjointXShift_block_slice_eval y α r, h]; rfl, fun h ↦ ?_⟩
    ext i
    have hi : P.embedding (P.index i) (P.invEmbedding i) = i := P.embedding_comp_inv i
    rw [← hi]
    exact congrFun ((coadjointXShift_block_slice_eval y α (P.index i)).trans (h (P.index i)))
      (P.invEmbedding i)
  rw [hblk_zero]
  refine forall_congr' fun r ↦ ?_
  have hy_nz : ∀ j : Fin (P.blocksFun r - 1), y (blockBetaIndex P r j) ≠ 0 :=
    apply_blockBetaIndex_ne_zero y r
  rcases Nat.even_or_odd (P.blocksFun r) with hev | hod
  · rw [blockOrbitAlphaCondition_of_even hev]
    refine ⟨fun h i ↦ ?_, fun h ↦ ?_⟩
    · have h0 : (fun k ↦ α (P.embedding r k)) = 0 :=
        (coadjointXShift_bijective_of_even hev hy_nz).1
          (h.trans (by ext; simp [coadjointXShift_def]))
      exact congrFun h0 i
    · rw [show (fun k ↦ α (P.embedding r k)) = 0 from funext h]
      ext; simp [coadjointXShift_def]
  · rw [blockOrbitAlphaCondition_of_odd hod, coadjointXShift_eq_zero_iff_adj_of_odd hod hy_nz]

private lemma embedding_zero_inj {n : ℕ} (P : Composition n) :
    Function.Injective (fun r : Fin P.length ↦ P.embedding r ⟨0, P.one_le_blocksFun r⟩) := by
  intro r₁ r₂ h
  have heq : P.blocksFinEquiv ⟨r₁, ⟨0, P.one_le_blocksFun r₁⟩⟩ =
      P.blocksFinEquiv ⟨r₂, ⟨0, P.one_le_blocksFun r₂⟩⟩ := h
  exact congrArg Sigma.fst (P.blocksFinEquiv.injective heq)

/-- Summing `(orbitRep e (coadjointOrbitEquivYAndOddFirstX.symm ⟨y, xs⟩)).character (elem α β)`
  over all odd-block first-`x` parameters `xs` yields `flockOrbitCharTerm e y α β`. -/
theorem sum_orbitRep_character_symm_eq_flockTerm {n : ℕ} {Fq : Type*} [Field Fq] [Fintype Fq]
    {e : AddChar Fq ℂ} (he : e ≠ 1) (y : Fin (n - 1) → Fq)
    (α : Fin n → Fq) (β : Fin (n - 1) → Fq) :
    (∑ xs : ({r : Fin (yZeroComposition y).length // Odd ((yZeroComposition y).blocksFun r)} → Fq),
        (orbitRep e (coadjointOrbitEquivYAndOddFirstX.symm ⟨y, xs⟩)).character (elem α β)) =
      flockOrbitCharTerm e y α β := by
  classical
  let P := yZeroComposition y
  simp_rw [orbitRep_character_elem_symm he y _ α β,
    ← coadjointXShift_eq_zero_iff_blockOrbitAlphaCondition y α]
  rw [flockOrbitCharTerm_def]
  by_cases hsh : coadjointXShift α y = 0
  · simp only [hsh, ↓reduceIte]
    have hpull : (∑ xs : ({r : Fin P.length // Odd (P.blocksFun r)} → Fq),
          (Fintype.card Fq : ℂ) ^ orbitHalfDim P *
            (∏ r : {r : Fin P.length // Odd (P.blocksFun r)},
              e (xs r * α (P.embedding r.1 ⟨0, P.one_le_blocksFun r.1⟩))) *
            (∏ j : Fin (n - 1), e (y j * β j))) =
        (Fintype.card Fq : ℂ) ^ orbitHalfDim P *
          (∑ xs : ({r : Fin P.length // Odd (P.blocksFun r)} → Fq),
            ∏ r : {r : Fin P.length // Odd (P.blocksFun r)},
              e (xs r * α (P.embedding r.1 ⟨0, P.one_le_blocksFun r.1⟩))) *
          (∏ j : Fin (n - 1), e (y j * β j)) := by
      rw [Finset.mul_sum, Finset.sum_mul]
    rw [hpull, ← Fintype.prod_sum fun (r : {r : Fin P.length // Odd (P.blocksFun r)}) (x : Fq) ↦
      e (x * α (P.embedding r.1 ⟨0, P.one_le_blocksFun r.1⟩))]
    congr 2
    rw [oddBlockStarts_def, Finset.prod_image fun r₁ _ r₂ _ h ↦ embedding_zero_inj P h,
      ← Finset.prod_coe_sort (Finset.univ.filter fun r : Fin P.length ↦ Odd (P.blocksFun r))]
    let eOdd : {r : Fin P.length // Odd (P.blocksFun r)} ≃
        {r : Fin P.length // r ∈ Finset.univ.filter (fun r ↦ Odd (P.blocksFun r))} :=
      ⟨fun ⟨r, hr⟩ ↦ ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩⟩,
       fun ⟨r, hr⟩ ↦ ⟨r, (Finset.mem_filter.mp hr).2⟩,
       fun _ ↦ rfl, fun _ ↦ rfl⟩
    exact Fintype.prod_equiv (M := ℂ) eOdd _ _ fun _ ↦ rfl
  · simp [hsh]

private lemma sigma_eq_of_fst_eq {α : Type*} {β : α → Type*}
    (p : Σ a : α, β a) {a₀ : α} (h : p.1 = a₀) : (⟨a₀, h ▸ p.2⟩ : Σ a : α, β a) = p := by
  rcases p with ⟨a, b⟩; dsimp only at h; subst h; rfl

private lemma cast_snd_of_sigma_eq {A : Type*} {B : A → Type*}
    {p : Σ a : A, B a} {a₀ : A} {b₀ : B a₀} (hp : p = ⟨a₀, b₀⟩) (h1 : p.1 = a₀) :
    h1 ▸ p.2 = b₀ := by
  subst hp; cases h1; rfl

private def sigmaFiberEquivOfFst {X A : Type*} {B : A → Type*}
    (e : X ≃ Σ a : A, B a) (f : X → A) (hf : ∀ x, (e x).1 = f x) (a₀ : A) :
    {x : X // f x = a₀} ≃ B a₀ where
  toFun x := (hf x.1).trans x.2 ▸ (e x.1).2
  invFun b := ⟨e.symm ⟨a₀, b⟩, (hf _).symm.trans (congrArg Sigma.fst (e.apply_symm_apply ⟨a₀, b⟩))⟩
  left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext <| by
    have h1 : (e x).1 = a₀ := (hf x).trans hx
    dsimp only
    rw [sigma_eq_of_fst_eq (e x) h1, e.symm_apply_apply]
  right_inv b := cast_snd_of_sigma_eq (e.apply_symm_apply ⟨a₀, b⟩) _

/-- Fiberwise identity: for any `y : Fin (n - 1) → Fq`, summing `(orbitRep e Ω).character` over all
  coadjoint orbits `Ω` with `orbitYCoord Ω = y` at `elem α β` yields `flockOrbitCharTerm e y α β`.
-/
theorem sum_orbitRep_character_fiber_eq_flockTerm {n : ℕ} {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] {e : AddChar Fq ℂ} (he : e ≠ 1) (y : Fin (n - 1) → Fq)
    (α : Fin n → Fq) (β : Fin (n - 1) → Fq) :
    (∑ Ω ∈ Finset.univ.filter (fun Ω : CoadjointOrbit n Fq ↦ orbitYCoord Ω = y),
        (orbitRep e Ω).character (elem α β)) =
      flockOrbitCharTerm e y α β := by
  rw [← sum_orbitRep_character_symm_eq_flockTerm he y α β, ← Finset.sum_coe_sort]
  let eSub : {Ω : CoadjointOrbit n Fq // Ω ∈ Finset.univ.filter (fun Ω ↦ orbitYCoord Ω = y)} ≃
      {Ω : CoadjointOrbit n Fq // orbitYCoord Ω = y} :=
    ⟨fun ⟨Ω, hΩ⟩ ↦ ⟨Ω, (Finset.mem_filter.mp hΩ).2⟩,
     fun ⟨Ω, hΩ⟩ ↦ ⟨Ω, Finset.mem_filter.mpr ⟨Finset.mem_univ Ω, hΩ⟩⟩,
     fun _ ↦ rfl, fun _ ↦ rfl⟩
  let eFib := eSub.trans (sigmaFiberEquivOfFst coadjointOrbitEquivYAndOddFirstX
    orbitYCoord coadjointOrbitEquivYAndOddFirstX_fst y)
  exact Fintype.sum_equiv eFib
    (fun Ω ↦ (orbitRep e Ω.1).character (elem α β))
    (fun xs ↦ (orbitRep e (coadjointOrbitEquivYAndOddFirstX.symm ⟨y, xs⟩)).character (elem α β))
    fun Ω ↦ congrArg (fun Ω' ↦ (orbitRep e Ω').character (elem α β))
      (congrArg Subtype.val (eFib.left_inv Ω)).symm

/-! ### 2. Per-Flock / Per-Container Character Decomposition -/

private lemma prod_sum_addChar_ite {n : ℕ} {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    {e : AddChar Fq ℂ} (he : e ≠ 1) (S : Finset (Fin n)) (α : Fin n → Fq) :
    (∏ i ∈ S, ∑ x : Fq, e (x * α i)) =
      if ∀ i ∈ S, α i = 0 then (Fintype.card Fq : ℂ) ^ S.card else 0 := by
  have hprim : e.IsPrimitive := AddChar.IsPrimitive.of_ne_one he
  have hterm : ∀ i : Fin n, (∑ x : Fq, e (x * α i)) =
      if α i = 0 then (Fintype.card Fq : ℂ) else 0 := fun i ↦ by
    rw [AddChar.sum_mulShift (α i) hprim, Nat.cast_ite, Nat.cast_zero]
  simp_rw [hterm]
  by_cases hall : ∀ i ∈ S, α i = 0
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hall h,
      Finset.prod_eq_pow_card (b := (Fintype.card Fq : ℂ)) fun i hi ↦
        ite_eq_left_iff.mpr fun h ↦ absurd (hall i hi) h]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hall]; push Not at hall
    rcases hall with ⟨i, hi, hne⟩
    exact Finset.prod_eq_zero hi (ite_eq_right_iff.mpr fun h ↦ absurd h hne)

private lemma indStabilizer_char_cast {n : ℕ} {Fq : Type*} [Field Fq] [Fintype Fq]
    (hn : 1 ≤ n) (e : AddChar Fq ℂ) (g : TwoDiagonalGroup n Fq)
    (p q : Σ S : {J : Finset (Fin n) // IsSparseSubset n J},
      (S.1 → Fqˣ) × (Fin (bInvariantCount S.1) → Fq)) (hpq : p = q) :
    (indStabilizerFDRep e p.1.1 p.1.2 (modelCoeffA hn p.1.2 p.2.1 p.2.2)
      (modelCoeffB hn p.1.2 p.2.1 p.2.2)
      (isValidStabilizerCharCoeff_modelCoeff hn p.1.2 p.2.1 p.2.2).2).character g =
    (indStabilizerFDRep e q.1.1 q.1.2 (modelCoeffA hn q.1.2 q.2.1 q.2.2)
      (modelCoeffB hn q.1.2 q.2.1 q.2.2)
      (isValidStabilizerCharCoeff_modelCoeff hn q.1.2 q.2.1 q.2.2).2).character g := by
  subst hpq; rfl

/-- **Per-Container Flock Decomposition (Nontrivial Case)**: for `1 ≤ n`, `e ≠ 1`, and any sparse
  subset `I ⊆ Fin n` with `I ≠ ∅` and `I ≠ {⟨0, hn⟩}`, the sum of `(mClassIndFDRep hn e c)`
  characters over conjugacy classes `c` in `C(I)` equals the sum of `(orbitRep e Ω).character` over
  all coadjoint orbits `Ω` whose composition belongs to the corresponding flock
  `((flockContainerEquiv hn).symm ⟨I, hI⟩).carrier`. -/
theorem sum_mClassIndFDRep_character_nontrivial_eq_sum_flock {n : ℕ} {Fq : Type*} [Field Fq]
    [Fintype Fq] (hn : 1 ≤ n) {I : Finset (Fin n)} (hI : IsSparseSubset n I)
    (hne : I ≠ ∅) (hI_ne : I ≠ {⟨0, hn⟩}) {e : AddChar Fq ℂ} (he : e ≠ 1) :
    (∑ c ∈ Finset.univ.filter (fun c : ConjClassesIn (mSet n Fq) ↦ mClassContainerSet c = I),
        (mClassIndFDRep hn e c).character) =
      ∑ Ω ∈ Finset.univ.filter (fun Ω : CoadjointOrbit n Fq ↦
          orbitComposition Ω ∈ ((flockContainerEquiv hn).symm ⟨I, hI⟩).carrier),
        (orbitRep e Ω).character := by
  classical
  let Fl := (flockContainerEquiv hn).symm ⟨I, hI⟩
  ext g
  rw [← elem_alphaCoord_betaCoord g]
  let α := alphaCoord g; let β := betaCoord g
  simp only [Finset.sum_apply]
  have hlhs : (∑ c ∈ Finset.univ.filter (fun c : ConjClassesIn (mSet n Fq) ↦
        mClassContainerSet c = I), (mClassIndFDRep hn e c).character (elem α β)) =
      ∑ uv : (I → Fqˣ) × (Fin (bInvariantCount I) → Fq),
        (indStabilizerFDRep e I hI (modelCoeffA hn hI uv.1 uv.2) (modelCoeffB hn hI uv.1 uv.2)
          (isValidStabilizerCharCoeff_modelCoeff hn hI uv.1 uv.2).2).character (elem α β) := by
    rw [← Finset.sum_coe_sort]
    let fCont : ConjClassesIn (mSet n Fq) → {J : Finset (Fin n) // IsSparseSubset n J} :=
      fun c ↦ ⟨mClassContainerSet c, isSparseSubset_mClassContainerSet c⟩
    let eSub : {c : ConjClassesIn (mSet n Fq) //
          c ∈ Finset.univ.filter (fun c ↦ mClassContainerSet c = I)} ≃
        {c : ConjClassesIn (mSet n Fq) // fCont c = ⟨I, hI⟩} :=
      ⟨fun ⟨c, hc⟩ ↦ ⟨c, Subtype.ext (Finset.mem_filter.mp hc).2⟩,
       fun ⟨c, hc⟩ ↦ ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, congrArg Subtype.val hc⟩⟩,
       fun _ ↦ rfl, fun _ ↦ rfl⟩
    let eC : {c : ConjClassesIn (mSet n Fq) //
          c ∈ Finset.univ.filter (fun c ↦ mClassContainerSet c = I)} ≃
        ((I → Fqˣ) × (Fin (bInvariantCount I) → Fq)) :=
      eSub.trans (sigmaFiberEquivOfFst (conjClassesInMSetEquivSigmaParams n Fq)
        fCont conjClassesInMSetEquivSigmaParams_fst ⟨I, hI⟩)
    refine Fintype.sum_equiv eC _ _ fun ⟨c, hc⟩ ↦ ?_
    rw [congrFun (character_mClassIndFDRep_eq_indStabilizerFDRep hn e c) (elem α β)]
    have hpair : (⟨⟨I, hI⟩, eC ⟨c, hc⟩⟩ : Σ S : {J : Finset (Fin n) // IsSparseSubset n J},
        (S.1 → Fqˣ) × (Fin (bInvariantCount S.1) → Fq)) =
        conjClassesInMSetEquivSigmaParams n Fq c :=
      sigma_eq_of_fst_eq (conjClassesInMSetEquivSigmaParams n Fq c) _
    exact indStabilizer_char_cast hn e (elem α β) (conjClassesInMSetEquivSigmaParams n Fq c)
      ⟨⟨I, hI⟩, eC ⟨c, hc⟩⟩ hpair.symm
  rw [hlhs]
  have hmid : (∑ uv : (I → Fqˣ) × (Fin (bInvariantCount I) → Fq),
        (indStabilizerFDRep e I hI (modelCoeffA hn hI uv.1 uv.2) (modelCoeffB hn hI uv.1 uv.2)
          (isValidStabilizerCharCoeff_modelCoeff hn hI uv.1 uv.2).2).character (elem α β)) =
      ∑ y : {y : Fin (n - 1) → Fq // yZeroComposition y ∈ Fl.carrier},
        flockOrbitCharTerm e y.1 α β := by
    have heqv := Fintype.sum_equiv (modelCoeffEquivOfNeSingletonZero hn hI hI_ne)
      (fun uv ↦ (indStabilizerFDRep e I hI (modelCoeffA hn hI uv.1 uv.2)
        (modelCoeffB hn hI uv.1 uv.2)
        (isValidStabilizerCharCoeff_modelCoeff hn hI uv.1 uv.2).2).character (elem α β))
      (fun yw ↦ if (∀ i ∈ oddBlockStarts (yZeroComposition yw.1.1) ∩ sparseMinus I, α i = 0) ∧
          coadjointXShift α yw.1.1 = 0 then
        (Fintype.card Fq : ℂ) ^ (sparseMinus I).card *
          ((∏ i ∈ activeAlphas hn I,
              e ((if hi : i ∈ activeAlphas hn I then yw.2 ⟨i, hi⟩ else 0) * α i)) *
            (∏ j : Fin (n - 1), e (yw.1.1 j * β j)))
      else 0)
      fun uv ↦ by
        simp only [modelCoeffEquivOfNeSingletonZero_fst_coe]
        rw [character_indStabilizerFDRep_elem e he I hI _ _ _ α β]
        refine if_congr (stabilizerAdjCondition_modelCoeffB_iff hn hI uv.1 uv.2 α) ?_ rfl
        congr 2
        rw [← Finset.prod_subset (activeAlphas_subset_sparsePlus hn hI)]
        · refine Finset.prod_congr rfl fun i hi ↦ ?_
          simp only [hi, ↓reduceDIte, modelCoeffEquivOfNeSingletonZero_snd_apply]
        · intro i _ hi_not
          have hne0 : ¬ (I = {⟨0, hn⟩} ∧ i = ⟨0, hn⟩) := fun h ↦ hI_ne h.1
          rw [modelCoeffA_def, dite_eq_right_iff.mpr fun h ↦ absurd h hi_not,
            dite_eq_right_iff.mpr fun h ↦ absurd h hne0, zero_mul, e.map_zero_eq_one]
    rw [heqv, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [flockOrbitCharTerm_def]
    by_cases hsh : coadjointXShift α y.1 = 0
    · simp only [hsh, and_true, ↓reduceIte]
      have hact := oddBlockStarts_inter_sparsePlus_eq_activeAlphas hn hI hne hI_ne y.2
      have hdim := orbitHalfDim_add_card_oddBlockStarts_inter_sparseMinus hn hI y.2
      have hpart : oddBlockStarts (yZeroComposition y.1) =
          (oddBlockStarts (yZeroComposition y.1) ∩ sparseMinus I) ∪
            (oddBlockStarts (yZeroComposition y.1) ∩ sparsePlus I) := by
        rw [← Finset.inter_union_distrib_left, sparseMinus_union_sparsePlus, Finset.inter_univ]
      have hdisj : Disjoint (oddBlockStarts (yZeroComposition y.1) ∩ sparseMinus I)
          (oddBlockStarts (yZeroComposition y.1) ∩ sparsePlus I) :=
        Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right
          (disjoint_sparseMinus_sparsePlus I)
      conv_rhs => rw [hpart, Finset.prod_union hdisj, hact,
        prod_sum_addChar_ite he (oddBlockStarts (yZeroComposition y.1) ∩ sparseMinus I) α]
      by_cases hα0 : ∀ i ∈ oddBlockStarts (yZeroComposition y.1) ∩ sparseMinus I, α i = 0
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hα0 h]
        have hlhs_if : ∀ x : activeAlphas hn I → Fq,
            (if ∀ i ∈ oddBlockStarts (yZeroComposition y.1) ∩ sparseMinus I, α i = 0 then
              (Fintype.card Fq : ℂ) ^ (sparseMinus I).card *
                ((∏ i ∈ activeAlphas hn I,
                    e ((if hi : i ∈ activeAlphas hn I then x ⟨i, hi⟩ else 0) * α i)) *
                  ∏ j : Fin (n - 1), e (y.1 j * β j))
            else 0) =
            (Fintype.card Fq : ℂ) ^ (sparseMinus I).card *
              ((∏ i ∈ activeAlphas hn I,
                  e ((if hi : i ∈ activeAlphas hn I then x ⟨i, hi⟩ else 0) * α i)) *
                ∏ j : Fin (n - 1), e (y.1 j * β j)) :=
          fun _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd hα0 h
        simp_rw [hlhs_if]
        have hprod_sum : (∑ w : activeAlphas hn I → Fq, ∏ i ∈ activeAlphas hn I,
              e ((if hi : i ∈ activeAlphas hn I then w ⟨i, hi⟩ else 0) * α i)) =
            ∏ i ∈ activeAlphas hn I, ∑ x : Fq, e (x * α i) := by
          have hp : ∀ w : activeAlphas hn I → Fq,
              (∏ i ∈ activeAlphas hn I,
                e ((if hi : i ∈ activeAlphas hn I then w ⟨i, hi⟩ else 0) * α i)) =
              ∏ i : activeAlphas hn I, e (w i * α i.1) := fun w ↦ by
            rw [← Finset.prod_attach (activeAlphas hn I)]
            exact Finset.prod_congr rfl fun i _ ↦ by simp only [i.2, ↓reduceDIte]
          simp_rw [hp, ← Fintype.prod_sum fun (i : activeAlphas hn I) (x : Fq) ↦ e (x * α i.1)]
          exact Finset.prod_attach (activeAlphas hn I) fun i ↦ ∑ x : Fq, e (x * α i)
        have hpull : (∑ x : activeAlphas hn I → Fq, (Fintype.card Fq : ℂ) ^ (sparseMinus I).card *
              ((∏ i ∈ activeAlphas hn I,
                  e ((if hi : i ∈ activeAlphas hn I then x ⟨i, hi⟩ else 0) * α i)) *
                ∏ j : Fin (n - 1), e (y.1 j * β j))) =
            (Fintype.card Fq : ℂ) ^ (sparseMinus I).card *
              (∑ x : activeAlphas hn I → Fq, ∏ i ∈ activeAlphas hn I,
                e ((if hi : i ∈ activeAlphas hn I then x ⟨i, hi⟩ else 0) * α i)) *
              (∏ j : Fin (n - 1), e (y.1 j * β j)) := by
          rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hpull, hprod_sum, ← hdim, pow_add]; ring
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hα0, zero_mul, mul_zero, zero_mul,
          Finset.sum_eq_zero fun _ _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hα0]
    · simp [hsh]
  rw [hmid]
  have hrhs : (∑ Ω ∈ Finset.univ.filter (fun Ω : CoadjointOrbit n Fq ↦
        orbitComposition Ω ∈ Fl.carrier), (orbitRep e Ω).character (elem α β)) =
      ∑ y ∈ Finset.univ.filter (fun y : Fin (n - 1) → Fq ↦ yZeroComposition y ∈ Fl.carrier),
        ∑ Ω ∈ Finset.univ.filter (fun Ω : CoadjointOrbit n Fq ↦ orbitYCoord Ω = y),
          (orbitRep e Ω).character (elem α β) := by
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext Ω; simp [orbitComposition_def]
    · intro y₁ _ y₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]; intro Ω h₁ h₂
      exact hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
  rw [hrhs]
  simp_rw [sum_orbitRep_character_fiber_eq_flockTerm he _ α β]
  rw [← Finset.sum_coe_sort
    (Finset.univ.filter fun y : Fin (n - 1) → Fq ↦ yZeroComposition y ∈ Fl.carrier)]
  let eY : {y : Fin (n - 1) → Fq //
        y ∈ Finset.univ.filter (fun y ↦ yZeroComposition y ∈ Fl.carrier)} ≃
      {y : Fin (n - 1) → Fq // yZeroComposition y ∈ Fl.carrier} :=
    ⟨fun ⟨y, hy⟩ ↦ ⟨y, (Finset.mem_filter.mp hy).2⟩,
     fun ⟨y, hy⟩ ↦ ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩⟩,
     fun _ ↦ rfl, fun _ ↦ rfl⟩
  exact Fintype.sum_equiv eY.symm _ _ fun _ ↦ rfl

/-! ### 3. Global Character Identity and Main Model Theorems -/

/-- **Global Model Character Theorem**: for `1 ≤ n` and any nontrivial additive character
  `e : AddChar Fq ℂ` (`e ≠ 1`), the character of `twoDiagonalModelRep hn e` equals the sum of the
  irreducible coadjoint-orbit characters `(orbitRep e Ω).character` over all
  `Ω : CoadjointOrbit n Fq`. -/
theorem character_twoDiagonalModelRep_eq_sum_orbitRep {n : ℕ} {Fq : Type*} [Field Fq] [Fintype Fq]
    (hn : 1 ≤ n) {e : AddChar Fq ℂ} (he : e ≠ 1) :
    (twoDiagonalModelRep hn e).character =
      ∑ Ω : CoadjointOrbit n Fq, (orbitRep e Ω).character := by
  classical
  ext g
  rw [← elem_alphaCoord_betaCoord g, character_twoDiagonalModelRep_elem hn he, Finset.sum_apply,
    ← Finset.sum_fiberwise_of_maps_to (g := orbitYCoord) (fun _ _ ↦ Finset.mem_univ _)]
  exact Finset.sum_congr rfl fun y _ ↦ (sum_orbitRep_character_fiber_eq_flockTerm he y _ _).symm

/-- Bundled `FDRep` character identity: `(twoDiagonalModelFDRep hn e).character` equals the sum of
  `(orbitRep e Ω).character` over all `Ω : CoadjointOrbit n Fq` (`e ≠ 1`). -/
theorem character_twoDiagonalModelFDRep_eq_sum_orbitRep {n : ℕ} {Fq : Type*} [Field Fq] [Fintype Fq]
    (hn : 1 ≤ n) {e : AddChar Fq ℂ} (he : e ≠ 1) :
    (twoDiagonalModelFDRep hn e).character =
      ∑ Ω : CoadjointOrbit n Fq, (orbitRep e Ω).character := by
  rw [character_twoDiagonalModelFDRep, character_twoDiagonalModelRep_eq_sum_orbitRep hn he]

/-- Geometric twisted-function character identity: `(twoDiagonalTwistedModelRep hn e).character`
  equals the sum of `(orbitRep e Ω).character` over all `Ω : CoadjointOrbit n Fq` (`e ≠ 1`). -/
theorem character_twoDiagonalTwistedModelRep_eq_sum_orbitRep {n : ℕ} {Fq : Type*} [Field Fq]
    [Fintype Fq] (hn : 1 ≤ n) {e : AddChar Fq ℂ} (he : e ≠ 1) :
    (twoDiagonalTwistedModelRep hn e).character =
      ∑ Ω : CoadjointOrbit n Fq, (orbitRep e Ω).character := by
  rw [character_twoDiagonalTwistedModelRep_eq_modelRep,
    character_twoDiagonalModelRep_eq_sum_orbitRep hn he]

private lemma notMem_ones_of_nontrivial_sparse_flock {n : ℕ} (hn : 1 ≤ n)
    (S : {I : Finset (Fin n) // IsSparseSubset n I}) (hS : S.1 ≠ ∅ ∧ S.1 ≠ {⟨0, hn⟩}) :
    Composition.ones n ∉ ((flockContainerEquiv hn).symm S).carrier := by
  intro hmem
  let F₀ : EvenFlock n := ⟨Composition.ones n, isEvenFlockTail_ones n⟩
  let F₁ : OddFlock n := ⟨Composition.ones n, isOddFlockHead_ones n⟩
  rcases (mem_flock_carrier_ones_iff _).mp hmem with h0 | h1
  · have hS0 : S = flockContainerEquiv hn (Sum.inl F₀) :=
      (flockContainerEquiv hn).symm_apply_eq.mp h0
    have hv := congrArg Subtype.val hS0
    rw [flockContainerEquiv_inl_coe, evenFlockSparse_ones] at hv
    exact hS.1 hv
  · have hS1 : S = flockContainerEquiv hn (Sum.inr F₁) :=
      (flockContainerEquiv hn).symm_apply_eq.mp h1
    have hv := congrArg Subtype.val hS1
    rw [flockContainerEquiv_inr_coe, oddFlockSparse_ones] at hv
    exact hS.2 hv

/-- Trivial-container (`I = ∅` and `I = {⟨0, hn⟩}`) character identity: the sum of induced
  characters over conjugacy classes in `C(∅) ∪ C({0})` equals the sum of `(orbitRep e Ω).character`
  over all `1`-dimensional coadjoint orbits (`orbitComposition Ω = Composition.ones n`). -/
theorem sum_mClassIndFDRep_character_trivial_eq_sum_ones {n : ℕ} {Fq : Type*} [Field Fq]
    [Fintype Fq] (hn : 1 ≤ n) {e : AddChar Fq ℂ} (he : e ≠ 1) :
    (∑ c ∈ Finset.univ.filter (fun c : ConjClassesIn (mSet n Fq) ↦
          mClassContainerSet c = ∅ ∨ mClassContainerSet c = {⟨0, hn⟩}),
        (mClassIndFDRep hn e c).character) =
      ∑ Ω ∈ Finset.univ.filter (fun Ω : CoadjointOrbit n Fq ↦
          orbitComposition Ω = Composition.ones n),
        (orbitRep e Ω).character := by
  classical
  let S_triv := Finset.univ.filter (fun c : ConjClassesIn (mSet n Fq) ↦
    mClassContainerSet c = ∅ ∨ mClassContainerSet c = {⟨0, hn⟩})
  let I_nt := (Finset.univ : Finset {I : Finset (Fin n) // IsSparseSubset n I}).filter
    (fun S ↦ S.1 ≠ ∅ ∧ S.1 ≠ {⟨0, hn⟩})
  have htot := character_twoDiagonalModelRep_eq_sum_orbitRep (Fq := Fq) hn he
  rw [twoDiagonalModelRep_def, character_piRep] at htot
  change (∑ c : ConjClassesIn (mSet n Fq), (mClassIndFDRep hn e c).character) =
    ∑ Ω : CoadjointOrbit n Fq, (orbitRep e Ω).character at htot
  have hlhs_part : (∑ c : ConjClassesIn (mSet n Fq), (mClassIndFDRep hn e c).character) =
      (∑ c ∈ S_triv, (mClassIndFDRep hn e c).character) +
        ∑ S ∈ I_nt, ∑ c ∈ Finset.univ.filter (fun c : ConjClassesIn (mSet n Fq) ↦
            mClassContainerSet c = S.1),
          (mClassIndFDRep hn e c).character := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun c : ConjClassesIn (mSet n Fq) ↦
        mClassContainerSet c = ∅ ∨ mClassContainerSet c = {⟨0, hn⟩})]
    congr 1
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_or, Finset.mem_biUnion, I_nt]
      exact ⟨fun h ↦ ⟨⟨mClassContainerSet c, isSparseSubset_mClassContainerSet c⟩, h, rfl⟩,
        fun ⟨S, hS, hc⟩ ↦ hc ▸ hS⟩
    · intro S₁ _ S₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]; intro c hc₁ hc₂
      exact hne (Subtype.ext
        ((Finset.mem_filter.mp hc₁).2.symm.trans (Finset.mem_filter.mp hc₂).2))
  have hrhs_part : (∑ Ω : CoadjointOrbit n Fq, (orbitRep e Ω).character) =
      (∑ Ω ∈ Finset.univ.filter (fun Ω : CoadjointOrbit n Fq ↦
          orbitComposition Ω = Composition.ones n), (orbitRep e Ω).character) +
        ∑ S ∈ I_nt, ∑ Ω ∈ Finset.univ.filter (fun Ω : CoadjointOrbit n Fq ↦
            orbitComposition Ω ∈ ((flockContainerEquiv hn).symm S).carrier),
          (orbitRep e Ω).character := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun Ω : CoadjointOrbit n Fq ↦ orbitComposition Ω = Composition.ones n)]
    congr 1
    rw [← Finset.sum_biUnion]
    · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext Ω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, I_nt]
      refine ⟨fun hne1 ↦ ?_, fun ⟨S, hS, hmem⟩ h1 ↦
        notMem_ones_of_nontrivial_sparse_flock hn S hS (h1 ▸ hmem)⟩
      obtain ⟨Fl, hFl_mem, _⟩ := existsUnique_flock_of_ne_ones hne1
      let S := flockContainerEquiv hn Fl
      refine ⟨S, ⟨fun hemp ↦ ?_, fun hsing ↦ ?_⟩, by simpa [S] using hFl_mem⟩
      · let F₀ : EvenFlock n := ⟨Composition.ones n, isEvenFlockTail_ones n⟩
        have hFl0 : Fl = Sum.inl F₀ := (flockContainerEquiv hn).injective (Subtype.ext (by
          change S.1 = _; rw [hemp, flockContainerEquiv_inl_coe, evenFlockSparse_ones]))
        rw [hFl0, Flock.carrier_inl,
          (EvenFlock.eq_ones_of_orbitHalfDim_eq_zero F₀ (orbitHalfDim_ones n)).2.2] at hFl_mem
        exact hne1 (Finset.mem_singleton.mp hFl_mem)
      · let F₁ : OddFlock n := ⟨Composition.ones n, isOddFlockHead_ones n⟩
        have hFl1 : Fl = Sum.inr F₁ := (flockContainerEquiv hn).injective (Subtype.ext (by
          change S.1 = _; rw [hsing, flockContainerEquiv_inr_coe, oddFlockSparse_ones]))
        rw [hFl1, Flock.carrier_inr,
          (OddFlock.eq_ones_of_orbitHalfDim_eq_zero F₁ (orbitHalfDim_ones n)).2.2] at hFl_mem
        exact hne1 (Finset.mem_singleton.mp hFl_mem)
    · intro S₁ hS₁ S₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]; intro Ω h₁ h₂
      have hm₁ := (Finset.mem_filter.mp h₁).2
      have hm₂ := (Finset.mem_filter.mp h₂).2
      have hne1 : orbitComposition Ω ≠ Composition.ones n := fun h1 ↦
        notMem_ones_of_nontrivial_sparse_flock hn S₁ (Finset.mem_filter.mp hS₁).2 (h1 ▸ hm₁)
      have huniq := (existsUnique_flock_of_ne_ones hne1).choose_spec.2
      have hFl_eq : (flockContainerEquiv hn).symm S₁ = (flockContainerEquiv hn).symm S₂ :=
        (huniq _ hm₁).trans (huniq _ hm₂).symm
      exact hne ((flockContainerEquiv hn).symm.injective hFl_eq)
  have hnt_eq : (∑ S ∈ I_nt, ∑ c ∈ Finset.univ.filter (fun c : ConjClassesIn (mSet n Fq) ↦
          mClassContainerSet c = S.1), (mClassIndFDRep hn e c).character) =
      ∑ S ∈ I_nt, ∑ Ω ∈ Finset.univ.filter (fun Ω : CoadjointOrbit n Fq ↦
          orbitComposition Ω ∈ ((flockContainerEquiv hn).symm S).carrier),
        (orbitRep e Ω).character :=
    Finset.sum_congr rfl fun S hS ↦
      sum_mClassIndFDRep_character_nontrivial_eq_sum_flock hn S.2
        (Finset.mem_filter.mp hS).2.1 (Finset.mem_filter.mp hS).2.2 he
  rw [hlhs_part, hrhs_part, hnt_eq] at htot
  exact add_right_cancel htot

/-- `twoDiagonalModelRep hn e` (`e ≠ 1`) is equivalent to the direct sum `piRep (orbitRep e)` of
  all coadjoint-orbit representations. -/
theorem nonempty_equiv_twoDiagonalModelRep_piRep_orbitRep {n : ℕ} {Fq : Type*} [Field Fq]
    [Fintype Fq] (hn : 1 ≤ n) {e : AddChar Fq ℂ} (he : e ≠ 1) :
    Nonempty ((twoDiagonalModelRep hn e).Equiv (piRep (orbitRep e))) := by
  have _ : Finite (TwoDiagonalGroup n Fq) := Finite.of_equiv _ (elemEquiv n Fq)
  exact nonempty_equiv_directSum_of_character_eq_sum (orbitRep e) (twoDiagonalModelRep hn e)
    (character_twoDiagonalModelRep_eq_sum_orbitRep hn he)

/-- `twoDiagonalTwistedModelRep hn e` (`e ≠ 1`) is equivalent to `piRep (orbitRep e)`. -/
theorem nonempty_equiv_twoDiagonalTwistedModelRep_piRep_orbitRep {n : ℕ} {Fq : Type*} [Field Fq]
    [Finite Fq] (hn : 1 ≤ n) {e : AddChar Fq ℂ} (he : e ≠ 1) :
    Nonempty ((twoDiagonalTwistedModelRep hn e).Equiv (piRep (orbitRep e))) := by
  let _ := Fintype.ofFinite Fq
  obtain ⟨φ₁⟩ := nonempty_equiv_twoDiagonalTwistedModelRep (Fq := Fq) hn e
  obtain ⟨φ₂⟩ := nonempty_equiv_twoDiagonalModelRep_piRep_orbitRep hn he
  exact ⟨φ₁.trans φ₂⟩

private noncomputable def piRepEquivOfEquiv {k G ι : Type*} [Semiring k] [Monoid G]
    {V W : ι → Type*} [∀ i, AddCommMonoid (V i)] [∀ i, Module k (V i)]
    [∀ i, AddCommMonoid (W i)] [∀ i, Module k (W i)]
    {ρ : ∀ i, Representation k G (V i)} {σ : ∀ i, Representation k G (W i)}
    (φ : ∀ i, (ρ i).Equiv (σ i)) : (piRep ρ).Equiv (piRep σ) :=
  Representation.Equiv.mk (LinearEquiv.piCongrRight fun i ↦ (φ i).toLinearEquiv) fun g ↦ by
    ext v i
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.piCongrRight_apply,
      piRep_apply]
    exact LinearMap.congr_fun ((φ i).isIntertwining' g) (v i)

/-- `twoDiagonalTwistedModelRep hn e` (`e ≠ 1`) is equivalent to the direct sum
  `piRep (orbitPiTensorRep e)` of the indexed tensor-product coadjoint-orbit representations. -/
theorem nonempty_equiv_twoDiagonalTwistedModelRep_piRep_orbitPiTensorRep {n : ℕ} {Fq : Type*}
    [Field Fq] [Finite Fq] (hn : 1 ≤ n) {e : AddChar Fq ℂ} (he : e ≠ 1) :
    Nonempty ((twoDiagonalTwistedModelRep hn e).Equiv (piRep (orbitPiTensorRep e))) := by
  obtain ⟨φ⟩ := nonempty_equiv_twoDiagonalTwistedModelRep_piRep_orbitRep hn he
  exact ⟨φ.trans (piRepEquivOfEquiv fun Ω ↦ (orbitPiTensorRepEquivOrbitRep e Ω).symm)⟩

/-- **Main Model Theorem (Direct-Sum Form)**: for `1 ≤ n` and any nontrivial complex additive
  character `e : AddChar Fq ℂ` (`e ≠ 1`) of a finite field `Fq`, `twoDiagonalModelRep hn e` is a
  model of `TwoDiagonalGroup n Fq` over `ℂ`. -/
theorem isModel_twoDiagonalModelRep {n : ℕ} {Fq : Type*} [Field Fq] [Fintype Fq]
    (hn : 1 ≤ n) {e : AddChar Fq ℂ} (he : e ≠ 1) :
    IsModel (twoDiagonalModelRep hn e) := by
  have _ : Finite (TwoDiagonalGroup n Fq) := Finite.of_equiv _ (elemEquiv n Fq)
  have _ : ∀ Ω : CoadjointOrbit n Fq, (orbitRep e Ω).IsIrreducible := isIrreducible_orbitRep he
  exact isModel_of_character_eq_sum_of_card_eq (orbitRep e)
    (pairwise_isEmpty_equiv_orbitRep he) card_coadjointOrbit_eq_card_conjClasses
    (twoDiagonalModelRep hn e) (character_twoDiagonalModelRep_eq_sum_orbitRep hn he)

/-- **Main Model Theorem (Bundled `FDRep` Form)**: for `1 ≤ n` and `e ≠ 1`,
  `twoDiagonalModelFDRep hn e` is a bundled model (`IsFDModel`) of `TwoDiagonalGroup n Fq`. -/
theorem isFDModel_twoDiagonalModelFDRep {n : ℕ} {Fq : Type*} [Field Fq] [Fintype Fq]
    (hn : 1 ≤ n) {e : AddChar Fq ℂ} (he : e ≠ 1) :
    IsFDModel (twoDiagonalModelFDRep hn e) :=
  (isModel_twoDiagonalModelRep hn he).of_equiv (twoDiagonalModelFDRepEquiv hn e).symm

/-- **Main Geometric Model Theorem (Twisted-Function Form)**: for `1 ≤ n` and any nontrivial
  complex additive character `e : AddChar Fq ℂ` (`e ≠ 1`) of a finite field `Fq`, the
  representation `twoDiagonalTwistedModelRep hn e` on sections `mSet n Fq → ℂ` of the equivariant
  line bundle over `M = mSet n Fq` is a model of `TwoDiagonalGroup n Fq` over `ℂ`. -/
theorem isModel_twoDiagonalTwistedModelRep {n : ℕ} {Fq : Type*} [Field Fq] [Finite Fq]
    (hn : 1 ≤ n) {e : AddChar Fq ℂ} (he : e ≠ 1) :
    IsModel (twoDiagonalTwistedModelRep hn e) := by
  let _ := Fintype.ofFinite Fq
  obtain ⟨φ⟩ := nonempty_equiv_twoDiagonalTwistedModelRep (Fq := Fq) hn e
  exact (isModel_twoDiagonalModelRep hn he).of_equiv φ.symm

/-- Unconditional canonical model theorem: for every finite field `Fq` and every `1 ≤ n`,
  `twoDiagonalTwistedModelRep hn (canonicalAddChar Fq)` is a model of `TwoDiagonalGroup n Fq`. -/
theorem isModel_twoDiagonalCanonicalTwistedRep {n : ℕ} (Fq : Type*) [Field Fq] [Finite Fq]
    (hn : 1 ≤ n) :
    IsModel (twoDiagonalTwistedModelRep hn (canonicalAddChar Fq)) :=
  isModel_twoDiagonalTwistedModelRep hn (canonicalAddChar_ne_one Fq)

/-- The cardinality of `mSet n Fq` equals the sum of the degrees of all irreducible complex
  representations `orbitRep e Ω` (`1 ≤ n`). -/
theorem card_mSet_eq_sum_finrank_orbitRep {n : ℕ} (Fq : Type*) [Field Fq] [Fintype Fq]
    [Fintype (mSet n Fq)] (hn : 1 ≤ n) :
    Fintype.card (mSet n Fq) =
      ∑ Ω : CoadjointOrbit n Fq,
        Module.finrank ℂ (OrbitCosetSpace (orbitComposition Ω) Fq → ℂ) := by
  have hchar := congrFun
    (character_twoDiagonalTwistedModelRep_eq_sum_orbitRep hn (canonicalAddChar_ne_one Fq)) 1
  rw [Representation.char_one, Module.finrank_pi, Finset.sum_apply] at hchar
  simp_rw [Representation.char_one] at hchar
  rw [← Nat.cast_sum] at hchar
  exact Nat.cast_injective (R := ℂ) hchar

/-- In characteristic `2`, the carrier subset `mSet n Fq` of `twoDiagonalTwistedModelRep` is
  precisely the Klyachko involution set `{g : TwoDiagonalGroup n Fq | g ^ 2 = 1}`. -/
theorem twoDiagonalTwistedModelRep_charTwo_carrier_eq_involutions (n : ℕ) (Fq : Type*) [Field Fq]
    [CharP Fq 2] :
    mSet n Fq = {g : TwoDiagonalGroup n Fq | g ^ 2 = 1} :=
  mSet_eq_involutions_of_charTwo n Fq

/-! ### 4. Intended-Domain Non-Vacuity Witnesses -/

/-- Concrete intended-domain non-vacuity check in characteristic `2` (`n = 6`, `Fq = ZMod 2`):
  `mSet 6 (ZMod 2)` coincides with the involution set `{g | g ^ 2 = 1}`, has `21 = F_8` sparse
  containers, and `twoDiagonalTwistedModelRep` on `mSet 6 (ZMod 2) → ℂ` is a model of the
  non-abelian group `TwoDiagonalGroup 6 (ZMod 2)` of order `2^11 = 2048`. -/
theorem intendedDomain_model_zmod2_n6 :
    mSet 6 (ZMod 2) = {g : TwoDiagonalGroup 6 (ZMod 2) | g ^ 2 = 1} ∧
      Fintype.card (TwoDiagonalGroup 6 (ZMod 2)) = 2048 ∧
      Nat.card {I : Finset (Fin 6) // IsSparseSubset 6 I} = 21 ∧
      IsModel (twoDiagonalTwistedModelRep (by decide : 1 ≤ 6) (canonicalAddChar (ZMod 2))) := by
  refine ⟨mSet_eq_involutions_of_charTwo 6 (ZMod 2), ?_, ?_,
    isModel_twoDiagonalCanonicalTwistedRep (ZMod 2) (by decide)⟩
  · rw [card_twoDiagonalGroup (ZMod 2) (by decide), ZMod.card]; decide
  · rw [Nat.card_eq_fintype_card, Fintype.card_subtype, card_sparseSubsets]; decide

/-- Concrete intended-domain non-vacuity check in odd characteristic (`n = 7`, `Fq = ZMod 3`):
  the involution set `{g | g ^ 2 = 1}` reduces to `{1}`, whereas `mSet 7 (ZMod 3)` decomposes into
  `34 = F_9` sparse containers and `twoDiagonalTwistedModelRep` on `mSet 7 (ZMod 3) → ℂ` is a
  model of `TwoDiagonalGroup 7 (ZMod 3)` of order `3^13 = 1594323`. -/
theorem intendedDomain_model_zmod3_n7 :
    {g : TwoDiagonalGroup 7 (ZMod 3) | g ^ 2 = 1} = {1} ∧
      Fintype.card (TwoDiagonalGroup 7 (ZMod 3)) = 3 ^ 13 ∧
      Nat.card {I : Finset (Fin 7) // IsSparseSubset 7 I} = 34 ∧
      IsModel (twoDiagonalTwistedModelRep (by decide : 1 ≤ 7) (canonicalAddChar (ZMod 3))) := by
  refine ⟨involutions_eq_singleton_one_of_two_ne_zero 7 (ZMod 3) (by decide), ?_, ?_,
    isModel_twoDiagonalCanonicalTwistedRep (ZMod 3) (by decide)⟩
  · rw [card_twoDiagonalGroup (ZMod 3) (by decide), ZMod.card]
  · rw [Nat.card_eq_fintype_card, Fintype.card_subtype, card_sparseSubsets]; decide

end Papers.arxiv_2507_03769
