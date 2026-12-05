module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valentin Promies, Jasper Nalbach, Erika
   Ábrahám, Paul Wagner, "More is Less: Adding Polynomials for Faster Explanations in NLSAT",
   arXiv:2512.14269, https://arxiv.org/abs/2512.14269. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Logic.Relation
public import Papers.arxiv_2512_14269.Defs
public import Papers.arxiv_2512_14269.Delineability
public import TauCeti.RingTheory.Polynomial.IrreducibleBasis.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import TauCeti.Analysis.Analytic.Submanifold.Basic
import TauCeti.RingTheory.Polynomial.Resultant.Basic
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

/-!
# Levelwise Single Cell Construction, `apx-scc`, and Theorem 1 (Correctness)

This module formalizes Algorithm 1 (`algo:levelwise`, Nalbach et al. 2024), Algorithm 2
(`algo:apx`), under-approximation containment (`main.tex:660-664`), and Theorem 1 (Correctness,
`main.tex:672-686`) of Promies, Nalbach, Ábrahám, and Wagner, *More is Less: Adding Polynomials
for Faster Explanations in NLSAT* (`arXiv:2512.14269`).

## Main definitions

* `Papers.arxiv_2512_14269.topPolys`, `lowerPolys`: level partitioning `P ∩ (ℙⱼ \ ℙⱼ₋₁)` and
  lower-level polynomials `P ∩ ℙⱼ₋₁`.
* `Papers.arxiv_2512_14269.squarefreeBasis`: irreducible/squarefree basis of a finite family in
  the top variable `xⱼ₊₁`.
* `Papers.arxiv_2512_14269.selectInterval`: Lines 4–8 of Algorithm 1 selecting the symbolic
  interval `Iⱼ` around `sⱼ`.
* `Papers.arxiv_2512_14269.ResultantSelector`, `ResultantSelector.IsSound`,
  `boundaryStarSelector`: heuristic partial-ordering resultant selection (`main.tex:412-415`) and
  its canonical boundary-star instantiation.
* `Papers.arxiv_2512_14269.levelwiseSCC`: Algorithm 1 (`levelwise-scc(P, s)`).
* `Papers.arxiv_2512_14269.ApxOracle`, `apxSCC`, `apxAddedPolys`: Algorithm 2 (`apx-scc(P, s)`)
  and the accumulated auxiliary polynomial set `Q = Q₁ ∪ … ∪ Qᵢ`.

## Main results

* `Papers.arxiv_2512_14269.levelwiseSCC_correct`: soundness of `levelwise-scc(P, s)` yielding a
  connected semialgebraic analytic submanifold solving SCC (Definition 1).
* `Papers.arxiv_2512_14269.apxSCC_eq_levelwiseSCC_union`: simulation of `apx-scc(P, s)` by
  `levelwise-scc(P ∪ Q, s)` (`main.tex:676-686`).
* `Papers.arxiv_2512_14269.apxSCC_correct`: Theorem 1 (Correctness, `main.tex:672-675`): if
  `apx-scc(P, s)` yields a cell `S`, then `S` solves SCC for `(P, s)`.
* `Papers.arxiv_2512_14269.apxSCC_subset_maximalSignInvariantCell` and
  `Papers.arxiv_2512_14269.apxSCC_ssubset_maximalSignInvariantCell`: containment and strict
  under-approximation relative to `S_max` (`main.tex:662-663`).
-/

public section

open MvPolynomial Polynomial Set

namespace Papers.arxiv_2512_14269

/-! ### Local GCD Structure, Level Partitioning, and Squarefree Bases -/

/-- A `NormalizedGCDMonoid` structure on `Poly j = MvPolynomial (Fin j) ℚ`, kept as an explicit
definition rather than a global instance to avoid orphan instances on `MvPolynomial`. -/
@[instance_reducible]
noncomputable def polyNormalizedGCDMonoid (j : ℕ) : NormalizedGCDMonoid (Poly j) := by
  classical
  let : NormalizationMonoid (Poly j) :=
    UniqueFactorizationMonoid.strongNormalizationMonoid.toNormalizationMonoid
  exact UniqueFactorizationMonoid.toNormalizedGCDMonoid (Poly j)

/-- Top-level polynomials `Pⱼ := P ∩ (ℙⱼ₊₁ \ ℙⱼ)` (`main.tex:370`). -/
noncomputable def topPolys {j : ℕ} (P : Finset (Poly (j + 1))) : Finset (Poly (j + 1)) := by
  classical
  exact P.filter IsTopLevel

/-- Lower-level polynomials extracted from `P ∩ ℙⱼ` by projecting `p = embedPoly q` to `q`. -/
noncomputable def lowerPolys {j : ℕ} (P : Finset (Poly (j + 1))) : Finset (Poly j) := by
  classical
  exact (P.filter fun p ↦ ¬ IsTopLevel p).image fun p ↦ (toUnivPoly j p).coeff 0

/-- Membership characterization for `topPolys`. -/
theorem mem_topPolys_iff {j : ℕ} {P : Finset (Poly (j + 1))} {p : Poly (j + 1)} :
    p ∈ topPolys P ↔ p ∈ P ∧ IsTopLevel p := by
  classical
  simp [topPolys]

/-- If `¬ IsTopLevel p`, then `p` is the embedding of `(toUnivPoly j p).coeff 0`. -/
theorem embedPoly_coeff_zero_of_not_isTopLevel {j : ℕ} {p : Poly (j + 1)}
    (hp : ¬ IsTopLevel p) :
    embedPoly (Nat.le_succ j) ((toUnivPoly j p).coeff 0) = p := by
  obtain ⟨q, rfl⟩ := (not_isTopLevel_iff_exists_embedPoly p).mp hp
  rw [toUnivPoly_embedPoly_succ, Polynomial.coeff_C_zero]

/-- Membership characterization for `lowerPolys`. -/
theorem mem_lowerPolys_iff {j : ℕ} {P : Finset (Poly (j + 1))} {q : Poly j} :
    q ∈ lowerPolys P ↔ embedPoly (Nat.le_succ j) q ∈ P := by
  classical
  simp only [lowerPolys, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨p, ⟨hpP, hnt⟩, rfl⟩
    rwa [embedPoly_coeff_zero_of_not_isTopLevel hnt]
  · intro hq
    refine ⟨embedPoly (Nat.le_succ j) q, ⟨hq, ?_⟩, ?_⟩
    · exact (not_isTopLevel_iff_exists_embedPoly _).mpr ⟨q, rfl⟩
    · rw [toUnivPoly_embedPoly_succ, Polynomial.coeff_C_zero]

/-- `topPolys` distributes over unions. -/
theorem topPolys_union {j : ℕ} (P Q : Finset (Poly (j + 1))) :
    topPolys (P ∪ Q) = topPolys P ∪ topPolys Q := by
  classical
  ext p
  simp only [mem_topPolys_iff, Finset.mem_union]
  tauto

/-- `lowerPolys` distributes over unions. -/
theorem lowerPolys_union {j : ℕ} (P Q : Finset (Poly (j + 1))) :
    lowerPolys (P ∪ Q) = lowerPolys P ∪ lowerPolys Q := by
  classical
  ext q
  simp only [mem_lowerPolys_iff, Finset.mem_union]

/-- Embedded lower-level polynomials have empty `topPolys`. -/
theorem topPolys_image_embedPoly {j : ℕ} (Q : Finset (Poly j)) :
    topPolys (Q.image (embedPoly (Nat.le_succ j))) = ∅ := by
  classical
  ext p
  simp only [mem_topPolys_iff, Finset.mem_image, Finset.notMem_empty, iff_false, not_and]
  rintro ⟨q, _, rfl⟩
  exact (not_isTopLevel_iff_exists_embedPoly _).mpr ⟨q, rfl⟩

/-- Embedded lower-level polynomials recover themselves under `lowerPolys`. -/
theorem lowerPolys_image_embedPoly {j : ℕ} (Q : Finset (Poly j)) :
    lowerPolys (Q.image (embedPoly (Nat.le_succ j))) = Q := by
  classical
  ext q
  simp only [mem_lowerPolys_iff, Finset.mem_image]
  constructor
  · rintro ⟨q', hq', heq⟩
    rwa [embedPoly_injective (Nat.le_succ j) heq] at hq'
  · intro hq
    exact ⟨q, hq, rfl⟩

/-- Canonical representative of each associate class in `(Poly j)[X]`. -/
private noncomputable def assocRep {j : ℕ} (q : Polynomial (Poly j)) : Polynomial (Poly j) :=
  Quot.out (Associates.mk q)

private lemma associated_assocRep {j : ℕ} (q : Polynomial (Poly j)) :
    Associated (assocRep q) q :=
  Associates.mk_eq_mk_iff_associated.mp (Associates.quot_out _)

private lemma assocRep_eq_of_associated {j : ℕ} {p q : Polynomial (Poly j)}
    (h : Associated p q) : assocRep p = assocRep q := by
  simp only [assocRep, Associates.mk_eq_mk_iff_associated.mpr h]

/-- A canonical irreducible (hence squarefree) basis of `P ⊆ Poly (j + 1)` with respect to `xⱼ₊₁`,
using canonical associate-class representatives so that `squarefreeBasis` is monotone and
idempotent. -/
noncomputable def squarefreeBasis {j : ℕ} (P : Finset (Poly (j + 1))) : Finset (Poly (j + 1)) := by
  classical
  let : NormalizedGCDMonoid (Poly j) := polyNormalizedGCDMonoid j
  exact ((Classical.choose (Finset.exists_isIrreducibleBasis (P.image (toUnivPoly j)))).image
    assocRep).image (toUnivPoly j).symm

/-- `squarefreeBasis P` maps to an irreducible basis of `P.image (toUnivPoly j)`. -/
theorem isIrreducibleBasis_squarefreeBasis {j : ℕ} (P : Finset (Poly (j + 1))) :
    (P.image (toUnivPoly j)).IsIrreducibleBasis ((squarefreeBasis P).image (toUnivPoly j)) := by
  classical
  let : NormalizedGCDMonoid (Poly j) := polyNormalizedGCDMonoid j
  set B₀ := Classical.choose (Finset.exists_isIrreducibleBasis (P.image (toUnivPoly j)))
  have hB₀ : (P.image (toUnivPoly j)).IsIrreducibleBasis B₀ :=
    Classical.choose_spec (Finset.exists_isIrreducibleBasis (P.image (toUnivPoly j)))
  have himg : (squarefreeBasis P).image (toUnivPoly j) = B₀.image assocRep := by
    unfold squarefreeBasis
    ext q
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨p, ⟨r, hr, rfl⟩, rfl⟩
      simpa using hr
    · intro hq
      exact ⟨(toUnivPoly j).symm q, ⟨q, hq, rfl⟩, by simp⟩
  rw [himg]
  have hrep_eq : ∀ q : Polynomial (Poly j),
      ∃ c : Poly j, IsUnit c ∧ q = Polynomial.C c * assocRep q := by
    intro q
    obtain ⟨u, hu⟩ := associated_assocRep q
    obtain ⟨c, hc, hcu⟩ := Polynomial.isUnit_iff.mp u.isUnit
    exact ⟨c, hc, by rw [hcu, mul_comm]; exact hu.symm⟩
  have hinj : Set.InjOn assocRep (B₀ : Set (Polynomial (Poly j))) := by
    intro b hb b' hb' heq
    apply hB₀.eq_of_associated b hb b' hb'
    exact (associated_assocRep b).symm.trans (heq ▸ associated_assocRep b')
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hq
    exact (associated_assocRep b).symm.irreducible (hB₀.irreducible b hb)
  · intro q hq
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨c, hc, heq⟩ := hrep_eq b
    have hdeg := hB₀.natDegree_pos b hb
    rw [heq, Polynomial.natDegree_C_mul_of_isUnit hc] at hdeg
    exact hdeg
  · intro q hq q' hq' hass
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨b', _, rfl⟩ := Finset.mem_image.mp hq'
    exact assocRep_eq_of_associated
      ((associated_assocRep b).symm.trans (hass.trans (associated_assocRep b')))
  · intro f hf
    obtain ⟨c, e, hfe⟩ := hB₀.exists_eq_C_mul_prod f hf
    choose r hr hreq using fun b : Polynomial (Poly j) ↦ hrep_eq b
    refine ⟨c * ∏ b ∈ B₀, r b ^ e b,
      fun q ↦ if h : ∃ b ∈ B₀, assocRep b = q then e (Classical.choose h) else 0, ?_⟩
    rw [hfe, Polynomial.C_mul, mul_assoc]
    congr 1
    rw [Finset.prod_image hinj, map_prod Polynomial.C, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun b hb ↦ ?_
    have hex : ∃ b' ∈ B₀, assocRep b' = assocRep b := ⟨b, hb, rfl⟩
    have hch : Classical.choose hex = b :=
      hinj (Classical.choose_spec hex).1 hb (Classical.choose_spec hex).2
    simp only [hex, ↓reduceDIte, hch]
    rw [Polynomial.C_pow, ← mul_pow, ← hreq b]
  · intro q hq
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨f, hf, hf0, hbf⟩ := hB₀.exists_dvd b hb
    exact ⟨f, hf, hf0, (associated_assocRep b).dvd.trans hbf⟩

/-- Every element of `squarefreeBasis P` is fixed by `assocRep` on `toUnivPoly`. -/
private lemma assocRep_toUnivPoly_of_mem_squarefreeBasis {j : ℕ} {P : Finset (Poly (j + 1))}
    {b : Poly (j + 1)} (hb : b ∈ squarefreeBasis P) :
    assocRep (toUnivPoly j b) = toUnivPoly j b := by
  classical
  unfold squarefreeBasis at hb
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hq
  simp only [AlgEquiv.apply_symm_apply]
  exact assocRep_eq_of_associated (associated_assocRep r)

/-- Monotonicity of `squarefreeBasis`: if `A ⊆ P`, then `squarefreeBasis A ⊆ squarefreeBasis P`. -/
theorem squarefreeBasis_mono {j : ℕ} {A P : Finset (Poly (j + 1))} (hAP : A ⊆ P) :
    squarefreeBasis A ⊆ squarefreeBasis P := by
  classical
  let : NormalizedGCDMonoid (Poly j) := polyNormalizedGCDMonoid j
  intro b hb
  have hIrrA := isIrreducibleBasis_squarefreeBasis A
  have hIrrP := isIrreducibleBasis_squarefreeBasis P
  have hbA := Finset.mem_image_of_mem (toUnivPoly j) hb
  obtain ⟨f', hf', hf'0, hdvd⟩ := hIrrA.exists_dvd (toUnivPoly j b) hbA
  obtain ⟨f, hfA, rfl⟩ := Finset.mem_image.mp hf'
  have hcond : ∃ b' ∈ (squarefreeBasis P).image (toUnivPoly j),
      Associated (toUnivPoly j b) b' :=
    (hIrrP.exists_associated_iff (hIrrA.irreducible _ hbA) (hIrrA.natDegree_pos _ hbA)).mpr
      ⟨toUnivPoly j f, Finset.mem_image_of_mem _ (hAP hfA), hf'0, hdvd⟩
  obtain ⟨b'', hb'', hass⟩ := hcond
  obtain ⟨b', hb'P, rfl⟩ := Finset.mem_image.mp hb''
  have heq : toUnivPoly j b = toUnivPoly j b' := by
    rw [← assocRep_toUnivPoly_of_mem_squarefreeBasis hb,
      ← assocRep_toUnivPoly_of_mem_squarefreeBasis hb'P]
    exact assocRep_eq_of_associated hass
  exact (toUnivPoly j).injective heq ▸ hb'P

/-- Idempotence of `squarefreeBasis`: `squarefreeBasis (squarefreeBasis P) = squarefreeBasis P`. -/
theorem squarefreeBasis_idem {j : ℕ} (P : Finset (Poly (j + 1))) :
    squarefreeBasis (squarefreeBasis P) = squarefreeBasis P := by
  classical
  let : NormalizedGCDMonoid (Poly j) := polyNormalizedGCDMonoid j
  have hIrrP := isIrreducibleBasis_squarefreeBasis P
  have hIrrB := isIrreducibleBasis_squarefreeBasis (squarefreeBasis P)
  ext b
  constructor
  · intro hb
    have hb' := Finset.mem_image_of_mem (toUnivPoly j) hb
    obtain ⟨g', hg', hg'0, hbg⟩ := hIrrB.exists_dvd _ hb'
    obtain ⟨g, hgP, rfl⟩ := Finset.mem_image.mp hg'
    obtain ⟨f', hf', hf'0, hgf⟩ := hIrrP.exists_dvd _ (Finset.mem_image_of_mem _ hgP)
    obtain ⟨b'', hb'', hass⟩ :=
      (hIrrP.exists_associated_iff (hIrrB.irreducible _ hb') (hIrrB.natDegree_pos _ hb')).mpr
        ⟨f', hf', hf'0, hbg.trans hgf⟩
    obtain ⟨b₀, hb₀, rfl⟩ := Finset.mem_image.mp hb''
    have heq : toUnivPoly j b = toUnivPoly j b₀ := by
      rw [← assocRep_toUnivPoly_of_mem_squarefreeBasis hb,
        ← assocRep_toUnivPoly_of_mem_squarefreeBasis hb₀]
      exact assocRep_eq_of_associated hass
    exact (toUnivPoly j).injective heq ▸ hb₀
  · intro hb
    have hb' := Finset.mem_image_of_mem (toUnivPoly j) hb
    have hne0 : toUnivPoly j b ≠ 0 := (hIrrP.irreducible _ hb').ne_zero
    obtain ⟨b'', hb'', hass⟩ :=
      (hIrrB.exists_associated_iff (hIrrP.irreducible _ hb') (hIrrP.natDegree_pos _ hb')).mpr
        ⟨toUnivPoly j b, hb', hne0, dvd_refl _⟩
    obtain ⟨b₀, hb₀, rfl⟩ := Finset.mem_image.mp hb''
    have heq : toUnivPoly j b = toUnivPoly j b₀ := by
      rw [← assocRep_toUnivPoly_of_mem_squarefreeBasis hb,
        ← assocRep_toUnivPoly_of_mem_squarefreeBasis hb₀]
      exact assocRep_eq_of_associated hass
    exact (toUnivPoly j).injective heq ▸ hb₀

/-- `squarefreeBasis P` maps to a squarefree basis of `P.image (toUnivPoly j)`. -/
theorem isSquarefreeBasis_squarefreeBasis {j : ℕ} (P : Finset (Poly (j + 1))) :
    (P.image (toUnivPoly j)).IsSquarefreeBasis ((squarefreeBasis P).image (toUnivPoly j)) :=
  (isIrreducibleBasis_squarefreeBasis P).isSquarefreeBasis

/-- Every member of `squarefreeBasis P` is top-level (`0 < degInLast b`). -/
theorem isTopLevel_of_mem_squarefreeBasis {j : ℕ} {P : Finset (Poly (j + 1))} {b : Poly (j + 1)}
    (hb : b ∈ squarefreeBasis P) : IsTopLevel b := by
  rw [isTopLevel_iff, ← natDegree_toUnivPoly]
  exact (isIrreducibleBasis_squarefreeBasis P).natDegree_pos (toUnivPoly j b)
    (Finset.mem_image_of_mem _ hb)

/-- If no polynomial in `P` is nullified over `r`, then no member of `squarefreeBasis P` is
nullified over `r`. -/
theorem not_isNullified_of_mem_squarefreeBasis {j : ℕ} {P : Finset (Poly (j + 1))}
    {r : Fin j → ℝ} (hnull : ∀ f ∈ P, ¬ IsNullified f r) {b : Poly (j + 1)}
    (hb : b ∈ squarefreeBasis P) : ¬ IsNullified b r := by
  obtain ⟨f', hf', -, hdvd⟩ :=
    (isIrreducibleBasis_squarefreeBasis P).exists_dvd (toUnivPoly j b)
      (Finset.mem_image_of_mem _ hb)
  obtain ⟨f, hfP, rfl⟩ := Finset.mem_image.mp hf'
  have hdvd' : substLower b r ∣ substLower f r := by
    rw [substLower_eq_map, substLower_eq_map]
    exact Polynomial.map_dvd _ hdvd
  intro hbnull
  have hb0 : substLower b r = 0 := (isNullified_iff_substLower_eq_zero b r).mp hbnull
  rw [hb0, zero_dvd_iff] at hdvd'
  exact hnull f hfP ((isNullified_iff_substLower_eq_zero f r).mpr hdvd')

/-- `realRoots` is invariant under associated scaling in `toUnivPoly`. -/
theorem realRoots_eq_of_associated_toUnivPoly {j : ℕ} {p q : Poly (j + 1)}
    (h : Associated (toUnivPoly j p) (toUnivPoly j q)) (r : Fin j → ℝ) :
    realRoots p r = realRoots q r := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨c, hc, hcu⟩ := Polynomial.isUnit_iff.mp u.isUnit
  have hcr : evalReal c r ≠ 0 := by
    have hcu' : IsUnit (polyToReal c) := by
      rw [polyToReal_eq_map]
      exact hc.map (MvPolynomial.map (algebraMap ℚ ℝ))
    rw [evalReal_eq_eval_polyToReal]
    exact (hcu'.map (MvPolynomial.eval r)).ne_zero
  have hsub : substLower q r = Polynomial.C (evalReal c r) * substLower p r := by
    have hq : toUnivPoly j q = Polynomial.C c * toUnivPoly j p := by
      rw [← hu, ← hcu, mul_comm]
    rw [substLower_eq_map, substLower_eq_map, hq, Polynomial.map_mul, Polynomial.map_C]
    rw [evalReal_eq_eval₂]
    rfl
  ext t
  simp only [mem_realRoots_iff_isRoot, Polynomial.IsRoot, hsub, Polynomial.eval_mul,
    Polynomial.eval_C, mul_eq_zero, hcr, false_or]

/-! ### Symbolic Interval Selection (Algorithm 1, Lines 4–8) -/

/-- Auxiliary evaluation of an indexed root expression `ξ` at `r` (defaulting to `0` on `none`). -/
private noncomputable def irVal {j : ℕ} (r : Fin j → ℝ) (ξ : IndexedRootExpr j) : ℝ :=
  (ξ.eval r).getD 0

private lemma eval_eq_some_irVal {j : ℕ} {B : Finset (Poly (j + 1))} {r : Fin j → ℝ}
    {ξ : IndexedRootExpr j} (hξ : ξ ∈ irExp B r) :
    ξ.eval r = some (irVal r ξ) := by
  have hne : ξ.eval r ≠ none := (mem_irExp_iff.mp hξ).2
  cases h : ξ.eval r with
  | none => exact absurd h hne
  | some v => simp [irVal, h]

/-- Lines 4–8 of Algorithm 1 (`main.tex:372-377`): given a basis `B` and sample `s ∈ ℝʲ⁺¹`, select
the symbolic interval `Iⱼ₊₁` containing `sⱼ₊₁` bounded by the closest roots of `B` over
`Fin.init s`. -/
noncomputable def selectInterval {j : ℕ} (B : Finset (Poly (j + 1))) (s : Fin (j + 1) → ℝ) :
    SymbolicInterval j := by
  classical
  let r := Fin.init s
  let t := s (Fin.last j)
  let E := irExp B r
  by_cases hE : E.Nonempty
  · by_cases hsec : ∃ ξ ∈ E, ξ.eval r = some t
    · exact .sec (Classical.choose hsec)
    · let below := E.filter fun ξ ↦ irVal r ξ < t
      let above := E.filter fun ξ ↦ t < irVal r ξ
      by_cases hbelow : below.Nonempty
      · by_cases habove : above.Nonempty
        · let lo := Classical.choose (Finset.exists_max_image below (irVal r) hbelow)
          let hi := Classical.choose (Finset.exists_min_image above (irVal r) habove)
          exact .sector lo hi
        · let lo := Classical.choose (Finset.exists_max_image below (irVal r) hbelow)
          exact .lower lo
      · by_cases habove : above.Nonempty
        · let hi := Classical.choose (Finset.exists_min_image above (irVal r) habove)
          exact .upper hi
        · exact .univ
  · exact .univ

/-- Specification of `selectInterval B s`: the sample coordinate lies in the interval, all interval
bounds lie in `irExp B (Fin.init s)`, and all roots in `irExp B (Fin.init s)` lie on the
appropriate side of the interval bounds at `Fin.init s`. -/
theorem selectInterval_spec {j : ℕ} (B : Finset (Poly (j + 1))) (s : Fin (j + 1) → ℝ) :
    let r := Fin.init s
    let t := s (Fin.last j)
    let I := selectInterval B s
    t ∈ I.eval r ∧
    (∀ ξ ∈ I.bounds, ξ ∈ irExp B r) ∧
    (I = .univ → irExp B r = ∅) ∧
    (∀ ξ, I = .lower ξ → ∀ ξ' ∈ irExp B r,
      ∀ v v', ξ.eval r = some v → ξ'.eval r = some v' → v' ≤ v) ∧
    (∀ ξ, I = .upper ξ → ∀ ξ' ∈ irExp B r,
      ∀ v v', ξ.eval r = some v → ξ'.eval r = some v' → v ≤ v') ∧
    (∀ lo hi, I = .sector lo hi →
      ∀ u w, lo.eval r = some u → hi.eval r = some w →
        u < t ∧ t < w ∧
        ∀ ξ' ∈ irExp B r, ∀ v', ξ'.eval r = some v' → v' ≤ u ∨ w ≤ v') := by
  classical
  intro r t I
  have hpart : ∀ ξ ∈ irExp B r, (¬ ∃ ξ₀ ∈ irExp B r, ξ₀.eval r = some t) →
      irVal r ξ < t ∨ t < irVal r ξ := by
    intro ξ hξ hnosec
    rcases lt_trichotomy (irVal r ξ) t with hlt | heq | hgt
    · exact Or.inl hlt
    · exfalso
      exact hnosec ⟨ξ, hξ, by rw [eval_eq_some_irVal hξ, heq]⟩
    · exact Or.inr hgt
  unfold I selectInterval
  dsimp only
  split_ifs with hE hsec hbelow habove habove'
  · set ξ := Classical.choose hsec
    have hξ : ξ ∈ irExp B r ∧ ξ.eval r = some t := Classical.choose_spec hsec
    refine ⟨?_, ?_, by simp, by simp, by simp, by simp⟩
    · simpa [SymbolicInterval.eval_sec] using hξ.2
    · intro η hη
      simp only [SymbolicInterval.bounds_sec, Finset.mem_singleton] at hη
      exact hη ▸ hξ.1
  · let below := (irExp B r).filter fun ξ ↦ irVal r ξ < t
    let above := (irExp B r).filter fun ξ ↦ t < irVal r ξ
    set lo := Classical.choose (Finset.exists_max_image below (irVal r) hbelow)
    set hi := Classical.choose (Finset.exists_min_image above (irVal r) habove)
    have hlo := Classical.choose_spec (Finset.exists_max_image below (irVal r) hbelow)
    have hhi := Classical.choose_spec (Finset.exists_min_image above (irVal r) habove)
    have hlo_mem : lo ∈ irExp B r := (Finset.mem_filter.mp hlo.1).1
    have hhi_mem : hi ∈ irExp B r := (Finset.mem_filter.mp hhi.1).1
    have hlo_lt : irVal r lo < t := (Finset.mem_filter.mp hlo.1).2
    have hhi_gt : t < irVal r hi := (Finset.mem_filter.mp hhi.1).2
    refine ⟨?_, ?_, by simp, by simp, by simp, ?_⟩
    · simp only [SymbolicInterval.eval_sector, mem_ofPred_eq]
      exact ⟨irVal r lo, irVal r hi, eval_eq_some_irVal hlo_mem, eval_eq_some_irVal hhi_mem,
        hlo_lt, hhi_gt⟩
    · intro η hη
      rw [SymbolicInterval.mem_bounds_sector] at hη
      rcases hη with rfl | rfl
      · exact hlo_mem
      · exact hhi_mem
    · intro lo' hi' heq u w hu hw
      cases heq
      have hu_eq : u = irVal r lo := by simp [irVal, hu]
      have hw_eq : w = irVal r hi := by simp [irVal, hw]
      rw [hu_eq, hw_eq]
      refine ⟨hlo_lt, hhi_gt, fun ξ' hξ' v' hv' ↦ ?_⟩
      have hv'_eq : v' = irVal r ξ' := by simp [irVal, hv']
      rw [hv'_eq]
      rcases hpart ξ' hξ' hsec with hlt | hgt
      · exact Or.inl (hlo.2 ξ' (Finset.mem_filter.mpr ⟨hξ', hlt⟩))
      · exact Or.inr (hhi.2 ξ' (Finset.mem_filter.mpr ⟨hξ', hgt⟩))
  · let below := (irExp B r).filter fun ξ ↦ irVal r ξ < t
    let above := (irExp B r).filter fun ξ ↦ t < irVal r ξ
    set lo := Classical.choose (Finset.exists_max_image below (irVal r) hbelow)
    have hlo := Classical.choose_spec (Finset.exists_max_image below (irVal r) hbelow)
    have hlo_mem : lo ∈ irExp B r := (Finset.mem_filter.mp hlo.1).1
    have hlo_lt : irVal r lo < t := (Finset.mem_filter.mp hlo.1).2
    refine ⟨?_, ?_, by simp, ?_, by simp, by simp⟩
    · simp only [SymbolicInterval.eval_lower, mem_ofPred_eq]
      exact ⟨irVal r lo, eval_eq_some_irVal hlo_mem, hlo_lt⟩
    · intro η hη
      simp only [SymbolicInterval.bounds_lower, Finset.mem_singleton] at hη
      exact hη ▸ hlo_mem
    · intro lo' heq ξ' hξ' v v' hv hv'
      cases heq
      have hv_eq : v = irVal r lo := by simp [irVal, hv]
      have hv'_eq : v' = irVal r ξ' := by simp [irVal, hv']
      rw [hv_eq, hv'_eq]
      rcases hpart ξ' hξ' hsec with hlt | hgt
      · exact hlo.2 ξ' (Finset.mem_filter.mpr ⟨hξ', hlt⟩)
      · exact absurd ⟨ξ', Finset.mem_filter.mpr ⟨hξ', hgt⟩⟩ habove
  · let above := (irExp B r).filter fun ξ ↦ t < irVal r ξ
    set hi := Classical.choose (Finset.exists_min_image above (irVal r) habove')
    have hhi := Classical.choose_spec (Finset.exists_min_image above (irVal r) habove')
    have hhi_mem : hi ∈ irExp B r := (Finset.mem_filter.mp hhi.1).1
    have hhi_gt : t < irVal r hi := (Finset.mem_filter.mp hhi.1).2
    refine ⟨?_, ?_, by simp, by simp, ?_, by simp⟩
    · simp only [SymbolicInterval.eval_upper, mem_ofPred_eq]
      exact ⟨irVal r hi, eval_eq_some_irVal hhi_mem, hhi_gt⟩
    · intro η hη
      simp only [SymbolicInterval.bounds_upper, Finset.mem_singleton] at hη
      exact hη ▸ hhi_mem
    · intro hi' heq ξ' hξ' v v' hv hv'
      cases heq
      have hv_eq : v = irVal r hi := by simp [irVal, hv]
      have hv'_eq : v' = irVal r ξ' := by simp [irVal, hv']
      rw [hv_eq, hv'_eq]
      rcases hpart ξ' hξ' hsec with hlt | hgt
      · exact absurd ⟨ξ', Finset.mem_filter.mpr ⟨hξ', hlt⟩⟩ hbelow
      · exact hhi.2 ξ' (Finset.mem_filter.mpr ⟨hξ', hgt⟩)
  · exfalso
    obtain ⟨ξ, hξ⟩ := hE
    rcases hpart ξ hξ hsec with hlt | hgt
    · exact hbelow ⟨ξ, Finset.mem_filter.mpr ⟨hξ, hlt⟩⟩
    · exact habove' ⟨ξ, Finset.mem_filter.mpr ⟨hξ, hgt⟩⟩
  · have hEempty : irExp B r = ∅ := Finset.not_nonempty_iff_eq_empty.mp hE
    refine ⟨by simp, by simp, fun _ ↦ hEempty, by simp, by simp, by simp⟩

/-! ### Partial-Ordering Resultant Selection (`main.tex:412-415`) -/

/-- A single comparison step justified either by same polynomial or by an edge in `E`, with
`≤` order at `r`. -/
@[expose] def DirectLeStep {j : ℕ} (E : Finset (IndexedRootExpr j × IndexedRootExpr j))
    (r : Fin j → ℝ) (ξ₁ ξ₂ : IndexedRootExpr j) : Prop :=
  (ξ₁.poly = ξ₂.poly ∨ (ξ₁, ξ₂) ∈ E ∨ (ξ₂, ξ₁) ∈ E) ∧
  ∃ v₁ v₂, ξ₁.eval r = some v₁ ∧ ξ₂.eval r = some v₂ ∧ v₁ ≤ v₂

/-- A single comparison step justified by same polynomial or an edge in `E`, with strict `<` order
at `r`. -/
@[expose] def DirectLtStep {j : ℕ} (E : Finset (IndexedRootExpr j × IndexedRootExpr j))
    (r : Fin j → ℝ) (ξ₁ ξ₂ : IndexedRootExpr j) : Prop :=
  (ξ₁.poly = ξ₂.poly ∨ (ξ₁, ξ₂) ∈ E ∨ (ξ₂, ξ₁) ∈ E) ∧
  ∃ v₁ v₂, ξ₁.eval r = some v₁ ∧ ξ₂.eval r = some v₂ ∧ v₁ < v₂

/-- A single comparison step justified by same polynomial or an edge in `E`, with equality `=` at
`r`. -/
@[expose] def DirectEqStep {j : ℕ} (E : Finset (IndexedRootExpr j × IndexedRootExpr j))
    (r : Fin j → ℝ) (ξ₁ ξ₂ : IndexedRootExpr j) : Prop :=
  (ξ₁.poly = ξ₂.poly ∨ (ξ₁, ξ₂) ∈ E ∨ (ξ₂, ξ₁) ∈ E) ∧
  ∃ v, ξ₁.eval r = some v ∧ ξ₂.eval r = some v

/-- Weak transitive ordering chain `ξ₁ ≤* ξ₂` justified by `E` at `r`. -/
@[expose] def WeakChain {j : ℕ} (E : Finset (IndexedRootExpr j × IndexedRootExpr j))
    (r : Fin j → ℝ) (ξ₁ ξ₂ : IndexedRootExpr j) : Prop :=
  Relation.ReflTransGen (DirectLeStep E r) ξ₁ ξ₂

/-- Strict transitive ordering chain `ξ₁ <* ξ₂` justified by `E` at `r`. -/
@[expose] def StrictChain {j : ℕ} (E : Finset (IndexedRootExpr j × IndexedRootExpr j))
    (r : Fin j → ℝ) (ξ₁ ξ₂ : IndexedRootExpr j) : Prop :=
  ∃ a b, WeakChain E r ξ₁ a ∧ DirectLtStep E r a b ∧ WeakChain E r b ξ₂

/-- Transitive equality chain `ξ₁ =* ξ₂` justified by `E` at `r`. -/
@[expose] def EqChain {j : ℕ} (E : Finset (IndexedRootExpr j × IndexedRootExpr j))
    (r : Fin j → ℝ) (ξ₁ ξ₂ : IndexedRootExpr j) : Prop :=
  Relation.ReflTransGen (DirectEqStep E r) ξ₁ ξ₂

/-- Heuristic resultant selector (`main.tex:412-415`): chooses pairs `(ξ₁, ξ₂)` of indexed root
expressions in `irExp B r` whose resultants `res_{xⱼ₊₁}[ξ₁.p, ξ₂.p]` are added to the projection
set. -/
structure ResultantSelector where
  /-- Pairs `(ξ₁, ξ₂)` of indexed root expressions selected for resultant projection at level
  `j + 1`. -/
  pairs : {j : ℕ} → Finset (Poly (j + 1)) → (Fin j → ℝ) → SymbolicInterval j →
    Finset (IndexedRootExpr j × IndexedRootExpr j)

/-- Soundness criterion for a `ResultantSelector` (`main.tex:412-415`): every selected pair lies in
`irExp B r`, and transitive chains of selected resultants preserve the boundary separation of `I`
and the strict inequality of sector endpoints. -/
@[expose] def ResultantSelector.IsSound (sel : ResultantSelector) : Prop :=
  ∀ {j : ℕ} (B : Finset (Poly (j + 1))) (r : Fin j → ℝ) (I : SymbolicInterval j),
    let E := sel.pairs B r I
    (∀ p ∈ E, p.1 ∈ irExp B r ∧ p.2 ∈ irExp B r) ∧
    (∀ ξ, I = .sec ξ → ξ ∈ irExp B r →
      ∀ ξ' ∈ irExp B r, ∀ v v', ξ.eval r = some v → ξ'.eval r = some v' →
        (v' = v → EqChain E r ξ ξ') ∧
        (v' < v → StrictChain E r ξ' ξ) ∧
        (v < v' → StrictChain E r ξ ξ')) ∧
    (∀ ξ, I = .lower ξ → ξ ∈ irExp B r →
      ∀ ξ' ∈ irExp B r, ∀ v v', ξ.eval r = some v → ξ'.eval r = some v' →
        v' ≤ v → WeakChain E r ξ' ξ) ∧
    (∀ ξ, I = .upper ξ → ξ ∈ irExp B r →
      ∀ ξ' ∈ irExp B r, ∀ v v', ξ.eval r = some v → ξ'.eval r = some v' →
        v ≤ v' → WeakChain E r ξ ξ') ∧
    (∀ lo hi, I = .sector lo hi → lo ∈ irExp B r → hi ∈ irExp B r →
      ∀ u w, lo.eval r = some u → hi.eval r = some w → u < w →
        StrictChain E r lo hi ∧
        (∀ ξ' ∈ irExp B r, ∀ v', ξ'.eval r = some v' →
          (v' ≤ u → WeakChain E r ξ' lo) ∧
          (w ≤ v' → WeakChain E r hi ξ')))

/-- Auxiliary definition of `boundaryStarSelector.pairs` by pattern matching on `I`. -/
noncomputable def boundaryStarPairs {j : ℕ} (B : Finset (Poly (j + 1))) (r : Fin j → ℝ) :
    SymbolicInterval j → Finset (IndexedRootExpr j × IndexedRootExpr j)
  | .univ => ∅
  | .sec ξ => by
      classical
      exact if ξ ∈ irExp B r then (irExp B r).image fun ξ' ↦ (ξ', ξ) else ∅
  | .lower ξ => by
      classical
      exact if ξ ∈ irExp B r then (irExp B r).image fun ξ' ↦ (ξ', ξ) else ∅
  | .upper ξ => by
      classical
      exact if ξ ∈ irExp B r then (irExp B r).image fun ξ' ↦ (ξ, ξ') else ∅
  | .sector lo hi => by
      classical
      let R := irExp B r
      exact if lo ∈ R ∧ hi ∈ R then
        insert (lo, hi)
          ((R.filter fun ξ' ↦ irVal r ξ' ≤ irVal r lo).image (fun ξ' ↦ (ξ', lo)) ∪
           (R.filter fun ξ' ↦ irVal r hi ≤ irVal r ξ').image (fun ξ' ↦ (hi, ξ')))
      else ∅

/-- The canonical boundary-star resultant selector (`main.tex:413-415`): connects every root below
`lo` to `lo`, every root above `hi` to `hi`, and connects `lo` to `hi` directly. -/
noncomputable def boundaryStarSelector : ResultantSelector where
  pairs := @boundaryStarPairs

/-- Membership characterization for `boundaryStarSelector.pairs` on `.upper ξ`. -/
theorem mem_boundaryStarSelector_pairs_upper {j : ℕ} (B : Finset (Poly (j + 1))) (r : Fin j → ℝ)
    {ξ : IndexedRootExpr j} (hξ : ξ ∈ irExp B r) (e : IndexedRootExpr j × IndexedRootExpr j) :
    e ∈ boundaryStarSelector.pairs B r (.upper ξ) ↔ ∃ ξ' ∈ irExp B r, e = (ξ, ξ') := by
  classical
  simp [boundaryStarSelector, boundaryStarPairs, hξ, eq_comm]

/-- `boundaryStarSelector` is a sound `ResultantSelector`. -/
theorem boundaryStarSelector_isSound : boundaryStarSelector.IsSound := by
  classical
  intro j B r I
  dsimp only [boundaryStarSelector]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · cases I with
    | univ => simp [boundaryStarPairs]
    | sec ξ =>
      simp only [boundaryStarPairs]
      split_ifs with hξ
      · intro p hp
        obtain ⟨ξ', hξ', rfl⟩ := Finset.mem_image.mp hp
        exact ⟨hξ', hξ⟩
      · simp
    | lower ξ =>
      simp only [boundaryStarPairs]
      split_ifs with hξ
      · intro p hp
        obtain ⟨ξ', hξ', rfl⟩ := Finset.mem_image.mp hp
        exact ⟨hξ', hξ⟩
      · simp
    | upper ξ =>
      simp only [boundaryStarPairs]
      split_ifs with hξ
      · intro p hp
        obtain ⟨ξ', hξ', rfl⟩ := Finset.mem_image.mp hp
        exact ⟨hξ, hξ'⟩
      · simp
    | sector lo hi =>
      simp only [boundaryStarPairs]
      split_ifs with hlh
      · intro p hp
        rcases Finset.mem_insert.mp hp with rfl | hmem
        · exact hlh
        · rcases Finset.mem_union.mp hmem with h1 | h2
          · obtain ⟨ξ', hξ', rfl⟩ := Finset.mem_image.mp h1
            exact ⟨(Finset.mem_filter.mp hξ').1, hlh.1⟩
          · obtain ⟨ξ', hξ', rfl⟩ := Finset.mem_image.mp h2
            exact ⟨hlh.2, (Finset.mem_filter.mp hξ').1⟩
      · simp
  · intro ξ hI hξ ξ' hξ' v v' hv hv'
    subst hI
    have hmem : (ξ', ξ) ∈ boundaryStarPairs B r (.sec ξ) := by
      simp only [boundaryStarPairs, hξ, ↓reduceIte]
      exact Finset.mem_image_of_mem _ hξ'
    refine ⟨fun heq ↦ ?_, fun hlt ↦ ?_, fun hgt ↦ ?_⟩
    · exact Relation.ReflTransGen.single ⟨Or.inr (Or.inr hmem), v, hv, heq ▸ hv'⟩
    · exact ⟨ξ', ξ, Relation.ReflTransGen.refl,
        ⟨Or.inr (Or.inl hmem), v', v, hv', hv, hlt⟩, Relation.ReflTransGen.refl⟩
    · exact ⟨ξ, ξ', Relation.ReflTransGen.refl,
        ⟨Or.inr (Or.inr hmem), v, v', hv, hv', hgt⟩, Relation.ReflTransGen.refl⟩
  · intro ξ hI hξ ξ' hξ' v v' hv hv' hle
    subst hI
    have hmem : (ξ', ξ) ∈ boundaryStarPairs B r (.lower ξ) := by
      simp only [boundaryStarPairs, hξ, ↓reduceIte]
      exact Finset.mem_image_of_mem _ hξ'
    exact Relation.ReflTransGen.single ⟨Or.inr (Or.inl hmem), v', v, hv', hv, hle⟩
  · intro ξ hI hξ ξ' hξ' v v' hv hv' hle
    subst hI
    have hmem : (ξ, ξ') ∈ boundaryStarPairs B r (.upper ξ) := by
      simp only [boundaryStarPairs, hξ, ↓reduceIte]
      exact Finset.mem_image_of_mem _ hξ'
    exact Relation.ReflTransGen.single ⟨Or.inr (Or.inl hmem), v, v', hv, hv', hle⟩
  · intro lo hi hI hlo hhi u w hu hw huw
    subst hI
    have hcond : lo ∈ irExp B r ∧ hi ∈ irExp B r := ⟨hlo, hhi⟩
    have hval_lo : irVal r lo = u := by simp [irVal, hu]
    have hval_hi : irVal r hi = w := by simp [irVal, hw]
    refine ⟨⟨lo, hi, Relation.ReflTransGen.refl, ?_, Relation.ReflTransGen.refl⟩, ?_⟩
    · refine ⟨Or.inr (Or.inl ?_), u, w, hu, hw, huw⟩
      simp only [boundaryStarPairs, hcond]
      exact Finset.mem_insert_self _ _
    · intro ξ' hξ' v' hv'
      have hval' : irVal r ξ' = v' := by simp [irVal, hv']
      refine ⟨fun hle ↦ ?_, fun hge ↦ ?_⟩
      · refine Relation.ReflTransGen.single ⟨Or.inr (Or.inl ?_), v', u, hv', hu, hle⟩
        simp only [boundaryStarPairs, hcond]
        refine Finset.mem_insert_of_mem (Finset.mem_union_left _ ?_)
        refine Finset.mem_image.mpr ⟨ξ', Finset.mem_filter.mpr ⟨hξ', ?_⟩, rfl⟩
        rw [hval', hval_lo]
        exact hle
      · refine Relation.ReflTransGen.single ⟨Or.inr (Or.inl ?_), w, v', hw, hv', hge⟩
        simp only [boundaryStarPairs, hcond]
        refine Finset.mem_insert_of_mem (Finset.mem_union_right _ ?_)
        refine Finset.mem_image.mpr ⟨ξ', Finset.mem_filter.mpr ⟨hξ', ?_⟩, rfl⟩
        rw [hval', hval_hi]
        exact hge

/-! ### Levelwise Projection and Algorithm 1 (`levelwise-scc`) -/

/-- Levelwise projection polynomials added on level `j + 1` (Lines 9–10 of Algorithm 1,
`main.tex:378-379`):
1. contents of `f ∈ P_top`,
2. truncation coefficients `truncationCoeffs b r` of `b ∈ B` (just `ldcfInLast b` when
   `ldcfInLast b` does not vanish at `r`),
3. discriminants `polyDiscr b` of `b ∈ B`,
4. resultants `polyResultant e.1.poly e.2.poly` of distinct-polynomial pairs selected by `sel`. -/
noncomputable def levelwiseProjection (sel : ResultantSelector) {j : ℕ}
    (P_top : Finset (Poly (j + 1))) (r : Fin j → ℝ) (I : SymbolicInterval j) :
    Finset (Poly j) := by
  classical
  let : NormalizedGCDMonoid (Poly j) := polyNormalizedGCDMonoid j
  let B := squarefreeBasis P_top
  let contents := P_top.image fun f ↦ (toUnivPoly j f).content
  let coeffs := B.biUnion fun b ↦ truncationCoeffs b r
  let discrs := B.image polyDiscr
  let resPairs := (sel.pairs B r I).filter fun e ↦ e.1.poly ≠ e.2.poly
  let ress := resPairs.image fun e ↦ polyResultant e.1.poly e.2.poly
  exact contents ∪ coeffs ∪ discrs ∪ ress

/-- Membership characterization for `levelwiseProjection`. -/
theorem mem_levelwiseProjection_iff (sel : ResultantSelector) {j : ℕ}
    {P_top : Finset (Poly (j + 1))} {r : Fin j → ℝ} {I : SymbolicInterval j} {q : Poly j} :
    q ∈ levelwiseProjection sel P_top r I ↔
      (∃ f ∈ P_top, @Polynomial.content _ _ (polyNormalizedGCDMonoid j) (toUnivPoly j f) = q) ∨
      (∃ b ∈ squarefreeBasis P_top, q ∈ truncationCoeffs b r) ∨
      (∃ b ∈ squarefreeBasis P_top, polyDiscr b = q) ∨
      (∃ e ∈ sel.pairs (squarefreeBasis P_top) r I,
        e.1.poly ≠ e.2.poly ∧ polyResultant e.1.poly e.2.poly = q) := by
  classical
  let : NormalizedGCDMonoid (Poly j) := polyNormalizedGCDMonoid j
  simp only [levelwiseProjection, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion,
    Finset.mem_filter, or_assoc, and_assoc]

/-- Algorithm 1 (`algo:levelwise`, `main.tex:362-382`): `levelwise-scc(P, s)` returns a locally
cylindrical symbolic cell `(I₁, …, Iᵢ)` or `none` (`FAIL`) if a top-level polynomial is nullified.
-/
noncomputable def levelwiseSCC (sel : ResultantSelector) :
    {i : ℕ} → Finset (Poly i) → (Fin i → ℝ) → Option (SymbolicCell i)
  | 0, _, _ => some .nil
  | _ + 1, P, s => by
      classical
      let P_top := topPolys P
      exact if ∃ p ∈ P_top, IsNullified p (Fin.init s) then
        none
      else
        let B := squarefreeBasis P_top
        let I := selectInterval B s
        let P_next := lowerPolys P ∪ levelwiseProjection sel P_top (Fin.init s) I
        (levelwiseSCC sel P_next (Fin.init s)).map (·.snoc I)

/-- Equation lemma for `levelwiseSCC` at dimension `0`. -/
@[simp]
theorem levelwiseSCC_zero (sel : ResultantSelector) (P : Finset (Poly 0)) (s : Fin 0 → ℝ) :
    levelwiseSCC sel P s = some .nil := (rfl)

/-- Equation lemma for `levelwiseSCC` at dimension `j + 1` when no top-level polynomial is
nullified. -/
theorem levelwiseSCC_succ_of_not_nullified (sel : ResultantSelector) {j : ℕ}
    (P : Finset (Poly (j + 1))) (s : Fin (j + 1) → ℝ)
    (hnull : ¬ ∃ p ∈ topPolys P, IsNullified p (Fin.init s)) :
    levelwiseSCC sel P s =
      let I := selectInterval (squarefreeBasis (topPolys P)) s
      let P_next := by
        classical
        exact lowerPolys P ∪ levelwiseProjection sel (topPolys P) (Fin.init s) I
      (levelwiseSCC sel P_next (Fin.init s)).map (·.snoc I) := by
  classical
  conv_lhs => unfold levelwiseSCC
  dsimp only
  simp only [hnull, ↓reduceIte]

/-- Equation lemma for `levelwiseSCC` at dimension `j + 1` when some top-level polynomial is
nullified. -/
theorem levelwiseSCC_succ_of_nullified (sel : ResultantSelector) {j : ℕ}
    (P : Finset (Poly (j + 1))) (s : Fin (j + 1) → ℝ)
    (hnull : ∃ p ∈ topPolys P, IsNullified p (Fin.init s)) :
    levelwiseSCC sel P s = none := by
  classical
  conv_lhs => unfold levelwiseSCC
  dsimp only
  simp only [hnull, ↓reduceIte]

/-- At level `1` (`Poly 1`), no top-level polynomial can ever be nullified over `![]`, so
`levelwiseSCC` always succeeds. -/
theorem levelwiseSCC_one_eq_some (sel : ResultantSelector) (P : Finset (Poly 1)) (s : Fin 1 → ℝ) :
    levelwiseSCC sel P s =
      some (SymbolicCell.nil.snoc (selectInterval (squarefreeBasis (topPolys P)) s)) := by
  classical
  have hno : ¬ ∃ p ∈ topPolys P, IsNullified p (Fin.init s) := by
    rintro ⟨p, hp, hnull⟩
    have htop : 0 < degInLast p := isTopLevel_iff.mp (mem_topPolys_iff.mp hp).2
    have hpne : toUnivPoly 0 p ≠ 0 := by
      intro h0
      rw [← natDegree_toUnivPoly, h0, Polynomial.natDegree_zero] at htop
      exact Nat.lt_irrefl 0 htop
    have hinj : Function.Injective (MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) (Fin.init s)) := by
      intro a b hab
      have hcomp : ∀ q : ℚ, MvPolynomial.eval₂Hom (algebraMap ℚ ℝ) (Fin.init s)
          ((MvPolynomial.isEmptyRingEquiv ℚ (Fin 0)).symm q) = algebraMap ℚ ℝ q := by
        intro q
        rw [MvPolynomial.isEmptyRingEquiv_symm_apply]
        simp
      apply (MvPolynomial.isEmptyRingEquiv ℚ (Fin 0)).injective
      apply (algebraMap ℚ ℝ).injective
      rw [← hcomp, ← hcomp, RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply]
      exact hab
    have hsub : substLower p (Fin.init s) = 0 :=
      (isNullified_iff_substLower_eq_zero p (Fin.init s)).mp hnull
    rw [substLower_eq_map] at hsub
    exact hpne ((Polynomial.map_injective _ hinj) (by simpa using hsub))
  simp [levelwiseSCC, hno]

/-! ### Correctness of Algorithm 1 (`levelwiseSCC_correct`) -/

private lemma exists_irExp_of_mem_realRoots {j : ℕ} {B : Finset (Poly (j + 1))} {b : Poly (j + 1)}
    {S : Set (Fin j → ℝ)} {s r : Fin j → ℝ} (hb : b ∈ B) (hs : s ∈ S) (hr : r ∈ S)
    (hnull : ∀ x ∈ S, ¬ IsNullified b x) (hdelin : IsDelineableOn b S)
    {y : ℝ} (hy : y ∈ realRoots b r) :
    ∃ ξ ∈ irExp B s, ξ.poly = b ∧ ξ.eval r = some y := by
  obtain ⟨_, k, θ, _, _, hmono, hroots, _⟩ := isDelineableOn_iff.mp hdelin
  have hsorted : ∀ (x : Fin j → ℝ) (hx : x ∈ S),
      sortedRealRoots b x = List.ofFn fun l : Fin k ↦ θ l ⟨x, hx⟩ := by
    intro x hx
    have hnd1 : (sortedRealRoots b x).Nodup := sortedRealRoots_nodup b x
    have hnd2 : (List.ofFn fun l : Fin k ↦ θ l ⟨x, hx⟩).Nodup :=
      (List.pairwise_ofFn.mpr (hmono ⟨x, hx⟩)).imp ne_of_lt
    have hperm : (sortedRealRoots b x).Perm (List.ofFn fun l : Fin k ↦ θ l ⟨x, hx⟩) := by
      refine (List.perm_ext_iff_of_nodup hnd1 hnd2).mpr fun z ↦ ?_
      rw [mem_sortedRealRoots_iff (hnull x hx), hroots ⟨x, hx⟩, List.mem_ofFn, Set.mem_range]
    exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h1 h2)
      ((sortedRealRoots_pairwise_lt b x).imp le_of_lt)
      ((List.pairwise_ofFn.mpr (hmono ⟨x, hx⟩)).imp le_of_lt)
  have hy_mem : y ∈ sortedRealRoots b r := (mem_sortedRealRoots_iff (hnull r hr)).mpr hy
  rw [hsorted r hr, List.mem_ofFn] at hy_mem
  obtain ⟨l, hl⟩ := hy_mem
  refine ⟨⟨b, l.val + 1⟩, ?_, rfl, ?_⟩
  · rw [mem_irExp_iff]
    refine ⟨hb, ?_⟩
    rw [IndexedRootExpr.eval_eq_getElem?_of_not_isNullified (hnull s hs) (Nat.succ_ne_zero l.val),
      hsorted s hs]
    simp [l.isLt]
  · rw [IndexedRootExpr.eval_eq_getElem?_of_not_isNullified (hnull r hr) (Nat.succ_ne_zero l.val),
      hsorted r hr]
    simp [l.isLt, hl]

private lemma directStep_transport {j d : ℕ} {B : Finset (Poly (j + 1))} {S : Set (Fin j → ℝ)}
    {s : Fin j → ℝ} (hs : s ∈ S) (hS : TauCeti.IsAnalyticSubmanifold d S)
    (hconn : IsPreconnected S) {P : Finset (Poly (j + 1))}
    (hB : (P.image (toUnivPoly j)).IsSquarefreeBasis (B.image (toUnivPoly j)))
    (hB_fiber : ∀ b ∈ B, (∀ r ∈ S, ¬ IsNullified b r) ∧
      (∀ r ∈ S, ∀ r' ∈ S, (substLower b r).natDegree = (substLower b r').natDegree))
    (hB_discr : ∀ b ∈ B, IsOrderInvariantOn (polyDiscr b) S)
    {E : Finset (IndexedRootExpr j × IndexedRootExpr j)}
    (hE_res : ∀ e ∈ E, e.1.poly ≠ e.2.poly → IsOrderInvariantOn (polyResultant e.1.poly e.2.poly) S)
    {ξ₁ ξ₂ : IndexedRootExpr j} (hξ₁ : ξ₁ ∈ irExp B s) (hξ₂ : ξ₂ ∈ irExp B s)
    (hrel : ξ₁.poly = ξ₂.poly ∨ (ξ₁, ξ₂) ∈ E ∨ (ξ₂, ξ₁) ∈ E)
    {v₁ v₂ : ℝ} (hv₁ : ξ₁.eval s = some v₁) (hv₂ : ξ₂.eval s = some v₂) :
    ∀ r ∈ S, ∃ u₁ u₂ : ℝ,
      ξ₁.eval r = some u₁ ∧ ξ₂.eval r = some u₂ ∧
      ((v₁ < v₂ → u₁ < u₂) ∧ (v₁ = v₂ → u₁ = u₂) ∧ (v₁ ≤ v₂ → u₁ ≤ u₂)) := by
  let : NormalizedGCDMonoid (Poly j) := polyNormalizedGCDMonoid j
  obtain ⟨hb₁, -⟩ := mem_irExp_iff.mp hξ₁
  obtain ⟨hb₂, -⟩ := mem_irExp_iff.mp hξ₂
  have hdeg_pos : ∀ b ∈ B, 0 < degInLast b := fun b hb ↦ by
    rw [← natDegree_toUnivPoly]
    exact hB.natDegree_pos (toUnivPoly j b) (Finset.mem_image_of_mem _ hb)
  have hdiscr_ne : ∀ b ∈ B, polyDiscr b ≠ 0 := fun b hb ↦ by
    rw [polyDiscr_eq_discr]
    exact hB.discr_ne_zero (Finset.mem_image_of_mem _ hb)
  by_cases hpeq : ξ₁.poly = ξ₂.poly
  · cases ξ₁ with
    | mk p₁ k₁ =>
      cases ξ₂ with
      | mk p₂ k₂ =>
        dsimp only at hpeq hb₁ hb₂ hv₁ hv₂ ⊢
        subst hpeq
        intro r hr
        obtain ⟨u₁, u₂, hu₁, hu₂, hlt, heq, _⟩ := indexedRootExpr_same_poly_order hs hS hconn
          (hB_fiber p₁ hb₁).1 (hB_fiber p₁ hb₁).2 (hdiscr_ne p₁ hb₁) (hB_discr p₁ hb₁) hv₁ hv₂ r hr
        exact ⟨u₁, u₂, hu₁, hu₂, hlt, heq, fun hle ↦
          (lt_or_eq_of_le hle).elim (fun h ↦ le_of_lt (hlt h)) (fun h ↦ le_of_eq (heq h))⟩
  · rcases hrel with h | h1 | h2
    · exact absurd h hpeq
    · have hres_ne : polyResultant ξ₁.poly ξ₂.poly ≠ 0 := by
        rw [polyResultant_eq_resultant]
        exact hB.resultant_ne_zero (Finset.mem_image_of_mem _ hb₁) (Finset.mem_image_of_mem _ hb₂)
          (fun h ↦ hpeq ((toUnivPoly j).injective h))
      have hres_ord : IsOrderInvariantOn (polyResultant ξ₁.poly ξ₂.poly) S :=
        hE_res (ξ₁, ξ₂) h1 hpeq
      cases ξ₁ with
      | mk p₁ k₁ =>
        cases ξ₂ with
        | mk p₂ k₂ =>
          dsimp only at hb₁ hb₂ hres_ne hres_ord hv₁ hv₂ ⊢
          intro r hr
          obtain ⟨u₁, u₂, hu₁, hu₂, hlt, heq, _⟩ := indexedRootExpr_order_invariant_of_resultant hs
            hS hconn (hdeg_pos p₁ hb₁) (hdeg_pos p₂ hb₂) (hB_fiber p₁ hb₁).1 (hB_fiber p₂ hb₂).1
            (hB_fiber p₁ hb₁).2 (hB_fiber p₂ hb₂).2 (hdiscr_ne p₁ hb₁) (hdiscr_ne p₂ hb₂)
            hres_ne (hB_discr p₁ hb₁) (hB_discr p₂ hb₂) hres_ord hv₁ hv₂ r hr
          exact ⟨u₁, u₂, hu₁, hu₂, hlt, heq, fun hle ↦
            (lt_or_eq_of_le hle).elim (fun h ↦ le_of_lt (hlt h)) (fun h ↦ le_of_eq (heq h))⟩
    · have hres_ne : polyResultant ξ₂.poly ξ₁.poly ≠ 0 := by
        rw [polyResultant_eq_resultant]
        exact hB.resultant_ne_zero (Finset.mem_image_of_mem _ hb₂) (Finset.mem_image_of_mem _ hb₁)
          (fun h ↦ hpeq ((toUnivPoly j).injective h).symm)
      have hres_ord : IsOrderInvariantOn (polyResultant ξ₂.poly ξ₁.poly) S :=
        hE_res (ξ₂, ξ₁) h2 (Ne.symm hpeq)
      cases ξ₁ with
      | mk p₁ k₁ =>
        cases ξ₂ with
        | mk p₂ k₂ =>
          dsimp only at hb₁ hb₂ hres_ne hres_ord hv₁ hv₂ ⊢
          intro r hr
          obtain ⟨u₂, u₁, hu₂, hu₁, _, heq21, hgt21⟩ := indexedRootExpr_order_invariant_of_resultant
            hs hS hconn (hdeg_pos p₂ hb₂) (hdeg_pos p₁ hb₁) (hB_fiber p₂ hb₂).1 (hB_fiber p₁ hb₁).1
            (hB_fiber p₂ hb₂).2 (hB_fiber p₁ hb₁).2 (hdiscr_ne p₂ hb₂) (hdiscr_ne p₁ hb₁)
            hres_ne (hB_discr p₂ hb₂) (hB_discr p₁ hb₁) hres_ord hv₂ hv₁ r hr
          exact ⟨u₁, u₂, hu₁, hu₂, hgt21, fun h ↦ (heq21 h.symm).symm, fun hle ↦
            (lt_or_eq_of_le hle).elim (fun h ↦ le_of_lt (hgt21 h))
              (fun h ↦ le_of_eq (heq21 h.symm).symm)⟩

private lemma weakChain_mem_right {j : ℕ} {B : Finset (Poly (j + 1))} {s : Fin j → ℝ}
    {E : Finset (IndexedRootExpr j × IndexedRootExpr j)}
    (hE_mem : ∀ e ∈ E, e.1 ∈ irExp B s ∧ e.2 ∈ irExp B s)
    {ξ₁ ξ₂ : IndexedRootExpr j} (hξ₁ : ξ₁ ∈ irExp B s) (hch : WeakChain E s ξ₁ ξ₂) :
    ξ₂ ∈ irExp B s := by
  induction hch with
  | refl => exact hξ₁
  | @tail b c _ hstep ih =>
    rcases hstep.1 with hpeq | h1 | h2
    · obtain ⟨_, v₂, _, hv₂, _⟩ := hstep.2
      exact mem_irExp_iff.mpr ⟨hpeq ▸ (mem_irExp_iff.mp ih).1, by rw [hv₂]; simp⟩
    · exact (hE_mem _ h1).2
    · exact (hE_mem _ h2).1

private lemma eqChain_mem_right {j : ℕ} {B : Finset (Poly (j + 1))} {s : Fin j → ℝ}
    {E : Finset (IndexedRootExpr j × IndexedRootExpr j)}
    (hE_mem : ∀ e ∈ E, e.1 ∈ irExp B s ∧ e.2 ∈ irExp B s)
    {ξ₁ ξ₂ : IndexedRootExpr j} (hξ₁ : ξ₁ ∈ irExp B s) (hch : EqChain E s ξ₁ ξ₂) :
    ξ₂ ∈ irExp B s := by
  induction hch with
  | refl => exact hξ₁
  | @tail b c _ hstep ih =>
    rcases hstep.1 with hpeq | h1 | h2
    · obtain ⟨v, _, hv₂⟩ := hstep.2
      exact mem_irExp_iff.mpr ⟨hpeq ▸ (mem_irExp_iff.mp ih).1, by rw [hv₂]; simp⟩
    · exact (hE_mem _ h1).2
    · exact (hE_mem _ h2).1

private lemma weakChain_transport {j d : ℕ} {B : Finset (Poly (j + 1))} {S : Set (Fin j → ℝ)}
    {s : Fin j → ℝ} (hs : s ∈ S) (hS : TauCeti.IsAnalyticSubmanifold d S)
    (hconn : IsPreconnected S) {P : Finset (Poly (j + 1))}
    (hB : (P.image (toUnivPoly j)).IsSquarefreeBasis (B.image (toUnivPoly j)))
    (hB_fiber : ∀ b ∈ B, (∀ r ∈ S, ¬ IsNullified b r) ∧
      (∀ r ∈ S, ∀ r' ∈ S, (substLower b r).natDegree = (substLower b r').natDegree))
    (hB_discr : ∀ b ∈ B, IsOrderInvariantOn (polyDiscr b) S)
    {E : Finset (IndexedRootExpr j × IndexedRootExpr j)}
    (hE_mem : ∀ e ∈ E, e.1 ∈ irExp B s ∧ e.2 ∈ irExp B s)
    (hE_res : ∀ e ∈ E, e.1.poly ≠ e.2.poly → IsOrderInvariantOn (polyResultant e.1.poly e.2.poly) S)
    {ξ₁ ξ₂ : IndexedRootExpr j} (hξ₁ : ξ₁ ∈ irExp B s) (hch : WeakChain E s ξ₁ ξ₂) :
    ∀ r ∈ S, ∀ u₁ u₂, ξ₁.eval r = some u₁ → ξ₂.eval r = some u₂ → u₁ ≤ u₂ := by
  induction hch with
  | refl =>
    intro r _ u₁ u₂ hu₁ hu₂
    rw [hu₁] at hu₂
    exact le_of_eq (Option.some.inj hu₂)
  | @tail b c h1b hstep ih =>
    have hb_mem : b ∈ irExp B s := weakChain_mem_right hE_mem hξ₁ h1b
    have hc_mem : c ∈ irExp B s := weakChain_mem_right hE_mem hξ₁ (h1b.tail hstep)
    intro r hr u₁ u₃ hu₁ hu₃
    obtain ⟨v₂, v₃, hv₂, hv₃, hvle⟩ := hstep.2
    obtain ⟨u₂, u₃', hu₂, hu₃', -, -, hle'⟩ := directStep_transport hs hS hconn hB hB_fiber
      hB_discr hE_res hb_mem hc_mem hstep.1 hv₂ hv₃ r hr
    have hu₃_eq : u₃ = u₃' := Option.some.inj (hu₃.symm.trans hu₃')
    exact (ih r hr u₁ u₂ hu₁ hu₂).trans (hu₃_eq ▸ hle' hvle)

private lemma eqChain_transport {j d : ℕ} {B : Finset (Poly (j + 1))} {S : Set (Fin j → ℝ)}
    {s : Fin j → ℝ} (hs : s ∈ S) (hS : TauCeti.IsAnalyticSubmanifold d S)
    (hconn : IsPreconnected S) {P : Finset (Poly (j + 1))}
    (hB : (P.image (toUnivPoly j)).IsSquarefreeBasis (B.image (toUnivPoly j)))
    (hB_fiber : ∀ b ∈ B, (∀ r ∈ S, ¬ IsNullified b r) ∧
      (∀ r ∈ S, ∀ r' ∈ S, (substLower b r).natDegree = (substLower b r').natDegree))
    (hB_discr : ∀ b ∈ B, IsOrderInvariantOn (polyDiscr b) S)
    {E : Finset (IndexedRootExpr j × IndexedRootExpr j)}
    (hE_mem : ∀ e ∈ E, e.1 ∈ irExp B s ∧ e.2 ∈ irExp B s)
    (hE_res : ∀ e ∈ E, e.1.poly ≠ e.2.poly → IsOrderInvariantOn (polyResultant e.1.poly e.2.poly) S)
    {ξ₁ ξ₂ : IndexedRootExpr j} (hξ₁ : ξ₁ ∈ irExp B s) (hch : EqChain E s ξ₁ ξ₂) :
    ∀ r ∈ S, ∀ u₁, ξ₁.eval r = some u₁ → ξ₂.eval r = some u₁ := by
  induction hch with
  | refl => intro _ _ _ h; exact h
  | @tail b c h1b hstep ih =>
    have hb_mem : b ∈ irExp B s := eqChain_mem_right hE_mem hξ₁ h1b
    have hc_mem : c ∈ irExp B s := eqChain_mem_right hE_mem hξ₁ (h1b.tail hstep)
    intro r hr u₁ hu₁
    have hub : b.eval r = some u₁ := ih r hr u₁ hu₁
    obtain ⟨v, hv₁, hv₂⟩ := hstep.2
    obtain ⟨u₂, u₃, hu₂, hu₃, -, heq', -⟩ := directStep_transport hs hS hconn hB hB_fiber
      hB_discr hE_res hb_mem hc_mem hstep.1 hv₁ hv₂ r hr
    have hu₂_eq : u₁ = u₂ := Option.some.inj (hub.symm.trans hu₂)
    rw [hu₂_eq, heq' rfl, ← hu₃]

private lemma strictChain_transport {j d : ℕ} {B : Finset (Poly (j + 1))} {S : Set (Fin j → ℝ)}
    {s : Fin j → ℝ} (hs : s ∈ S) (hS : TauCeti.IsAnalyticSubmanifold d S)
    (hconn : IsPreconnected S) {P : Finset (Poly (j + 1))}
    (hB : (P.image (toUnivPoly j)).IsSquarefreeBasis (B.image (toUnivPoly j)))
    (hB_fiber : ∀ b ∈ B, (∀ r ∈ S, ¬ IsNullified b r) ∧
      (∀ r ∈ S, ∀ r' ∈ S, (substLower b r).natDegree = (substLower b r').natDegree))
    (hB_discr : ∀ b ∈ B, IsOrderInvariantOn (polyDiscr b) S)
    {E : Finset (IndexedRootExpr j × IndexedRootExpr j)}
    (hE_mem : ∀ e ∈ E, e.1 ∈ irExp B s ∧ e.2 ∈ irExp B s)
    (hE_res : ∀ e ∈ E, e.1.poly ≠ e.2.poly → IsOrderInvariantOn (polyResultant e.1.poly e.2.poly) S)
    {ξ₁ ξ₂ : IndexedRootExpr j} (hξ₁ : ξ₁ ∈ irExp B s) (hξ₂ : ξ₂ ∈ irExp B s)
    (hch : StrictChain E s ξ₁ ξ₂) :
    ∀ r ∈ S, ∃ u₁ u₂, ξ₁.eval r = some u₁ ∧ ξ₂.eval r = some u₂ ∧ u₁ < u₂ := by
  let : NormalizedGCDMonoid (Poly j) := polyNormalizedGCDMonoid j
  have hdiscr_ne : ∀ b ∈ B, polyDiscr b ≠ 0 := fun b hb ↦ by
    rw [polyDiscr_eq_discr]
    exact hB.discr_ne_zero (Finset.mem_image_of_mem _ hb)
  have hdef_on : ∀ ξ ∈ irExp B s, ∀ r ∈ S, ∃ u, ξ.eval r = some u := by
    intro ξ hξ r hr
    obtain ⟨hb, hdef⟩ := mem_irExp_iff.mp hξ
    obtain ⟨D, -, -⟩ := exists_analytic_delineation_of_orderAt_discr_eq hS hconn
      (hB_fiber ξ.poly hb).1 (hB_fiber ξ.poly hb).2 (hdiscr_ne ξ.poly hb) (hB_discr ξ.poly hb)
    cases ξ with
    | mk p k =>
      dsimp only at hb hdef ⊢
      have hk := index_bounds_of_eval_ne_none D (hB_fiber p hb).1 hs hdef
      exact ⟨_, eval_indexedRootExpr_of_delineation D (hB_fiber p hb).1 hk.1 hk.2 hr⟩
  obtain ⟨a, b, h1a, hab, hb2⟩ := hch
  have ha_mem : a ∈ irExp B s := weakChain_mem_right hE_mem hξ₁ h1a
  have hb_mem : b ∈ irExp B s := by
    rcases hab.1 with hpeq | h1 | h2
    · obtain ⟨_, vb, _, hvb, _⟩ := hab.2
      exact mem_irExp_iff.mpr ⟨hpeq ▸ (mem_irExp_iff.mp ha_mem).1, by rw [hvb]; simp⟩
    · exact (hE_mem _ h1).2
    · exact (hE_mem _ h2).1
  intro r hr
  obtain ⟨u₁, hu₁⟩ := hdef_on ξ₁ hξ₁ r hr
  obtain ⟨u₂, hu₂⟩ := hdef_on ξ₂ hξ₂ r hr
  obtain ⟨va, vb, hva, hvb, hvlt⟩ := hab.2
  obtain ⟨ua, ub, hua, hub, hlt', -, -⟩ := directStep_transport hs hS hconn hB hB_fiber hB_discr
    hE_res ha_mem hb_mem hab.1 hva hvb r hr
  have h1 : u₁ ≤ ua := weakChain_transport hs hS hconn hB hB_fiber hB_discr hE_mem hE_res
    hξ₁ h1a r hr u₁ ua hu₁ hua
  have h2 : ub ≤ u₂ := weakChain_transport hs hS hconn hB hB_fiber hB_discr hE_mem hE_res
    hb_mem hb2 r hr ub u₂ hub hu₂
  exact ⟨u₁, u₂, hu₁, hu₂, lt_of_le_of_lt h1 (lt_of_lt_of_le (hlt' hvlt) h2)⟩

/-- Full inductive correctness invariant for `levelwiseSCC`: every successful call returns a
connected semialgebraic analytic submanifold containing `s` on which every `p ∈ P` is both
order-invariant and sign-invariant. -/
theorem levelwiseSCC_correct_aux {sel : ResultantSelector} (hsel : sel.IsSound) :
    ∀ {i : ℕ} {P : Finset (Poly i)} {s : Fin i → ℝ} {cell : SymbolicCell i},
      levelwiseSCC sel P s = some cell →
      s ∈ cell.toSet ∧
      IsCell cell.toSet ∧
      TauCeti.IsSemialgebraic cell.toSet ∧
      (∃ d, TauCeti.IsAnalyticSubmanifold d cell.toSet) ∧
      ∀ p ∈ P, IsOrderInvariantOn p cell.toSet ∧ IsSignInvariantOn p cell.toSet
  | 0, P, s, cell, _ => by
    cases cell with
    | nil =>
      rw [SymbolicCell.toSet_nil]
      have huniv : (Set.univ : Set (Fin 0 → ℝ)) = {s} := by
        ext x
        simp [Subsingleton.elim x s]
      refine ⟨trivial, ?_, TauCeti.isSemialgebraic_univ, ?_, ?_⟩
      · rw [isCell_iff, huniv]
        exact isConnected_singleton
      · refine ⟨0, ?_⟩
        rw [huniv]
        exact TauCeti.isAnalyticSubmanifold_singleton s
      · intro p _
        have hord : IsOrderInvariantOn p Set.univ := by
          rw [isOrderInvariantOn_iff]
          intro r _ r' _
          rw [Subsingleton.elim r r']
        refine ⟨hord, hord.isSignInvariantOn ?_⟩
        rw [huniv]
        exact isPreconnected_singleton
  | j + 1, P, s, cell, hres => by
    classical
    let : NormalizedGCDMonoid (Poly j) := polyNormalizedGCDMonoid j
    unfold levelwiseSCC at hres
    dsimp only at hres
    by_cases hnull : ∃ p ∈ topPolys P, IsNullified p (Fin.init s)
    · simp [hnull] at hres
    simp only [hnull, ↓reduceIte] at hres
    push Not at hnull
    set P_top := topPolys P
    set B := squarefreeBasis P_top
    set I := selectInterval B s
    set P_next := lowerPolys P ∪ levelwiseProjection sel P_top (Fin.init s) I
    cases hrec : levelwiseSCC sel P_next (Fin.init s) with
    | none => simp [hrec] at hres
    | some base =>
      simp only [hrec, Option.map_some, Option.some.injEq] at hres
      subst hres
      obtain ⟨hs_base, hcell_base, hsemi_base, ⟨d, hana_base⟩, hord_next⟩ :=
        levelwiseSCC_correct_aux hsel hrec
      set S := base.toSet
      have hconn_base : IsConnected S := isCell_iff.mp hcell_base
      have hSq : (P_top.image (toUnivPoly j)).IsSquarefreeBasis (B.image (toUnivPoly j)) :=
        isSquarefreeBasis_squarefreeBasis P_top
      have hcontent : ∀ f ∈ P_top, IsOrderInvariantOn (toUnivPoly j f).content S := by
        intro f hf
        refine (hord_next _ (Finset.mem_union_right _ ?_)).1
        unfold levelwiseProjection
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image_of_mem _ hf)))
      have hB_null : ∀ b ∈ B, ¬ IsNullified b (Fin.init s) :=
        fun b hb ↦ not_isNullified_of_mem_squarefreeBasis hnull hb
      have hB_coeff : ∀ b ∈ B, ∀ c ∈ truncationCoeffs b (Fin.init s), IsOrderInvariantOn c S := by
        intro b hb c hc
        refine (hord_next _ (Finset.mem_union_right _ ?_)).1
        unfold levelwiseProjection
        refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))
        exact Finset.mem_biUnion.mpr ⟨b, hb, hc⟩
      have hB_discr : ∀ b ∈ B, IsOrderInvariantOn (polyDiscr b) S := by
        intro b hb
        refine (hord_next _ (Finset.mem_union_right _ ?_)).1
        unfold levelwiseProjection
        exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hb))
      have hB_fiber : ∀ b ∈ B, (∀ r ∈ S, ¬ IsNullified b r) ∧
          (∀ r ∈ S, ∀ r' ∈ S, (substLower b r).natDegree = (substLower b r').natDegree) :=
        fun b hb ↦ fiber_nonzero_and_const_deg_of_truncationCoeffs_orderInvariant hs_base
          (hB_null b hb) (hB_coeff b hb)
      have hB_discr_ne : ∀ b ∈ B, polyDiscr b ≠ 0 := fun b hb ↦ by
        rw [polyDiscr_eq_discr]
        exact hSq.discr_ne_zero (Finset.mem_image_of_mem _ hb)
      have hB_delin : ∀ b ∈ B, IsDelineableOn b S := by
        intro b hb
        have hbne : b ≠ 0 := by
          intro h0
          have htop := isTopLevel_iff.mp (isTopLevel_of_mem_squarefreeBasis hb)
          rw [← natDegree_toUnivPoly, h0, map_zero, Polynomial.natDegree_zero] at htop
          exact Nat.lt_irrefl 0 htop
        exact isDelineableOn_of_orderAt_discr_eq hbne hana_base hconn_base.isPreconnected
          (hB_fiber b hb).1 (hB_fiber b hb).2 (hB_discr_ne b hb) (hB_discr b hb)
      obtain ⟨ht_mem, hI_bounds, hI_univ, hI_lower, hI_upper, hI_sec_spec⟩ :=
        selectInterval_spec B s
      set E := sel.pairs B (Fin.init s) I
      obtain ⟨hE_mem, hsel_sec, hsel_low, hsel_upp, hsel_sector⟩ := hsel B (Fin.init s) I
      have hE_res : ∀ e ∈ E, e.1.poly ≠ e.2.poly →
          IsOrderInvariantOn (polyResultant e.1.poly e.2.poly) S := by
        intro e he hne
        refine (hord_next _ (Finset.mem_union_right _ ?_)).1
        unfold levelwiseProjection
        refine Finset.mem_union_right _ ?_
        exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨he, hne⟩, rfl⟩
      have hI_sector : ∀ lo hi, I = .sector lo hi → ∀ r ∈ S,
          ∃ u v, lo.eval r = some u ∧ hi.eval r = some v ∧ u < v := by
        intro lo hi hI r hr
        have hlo_mem : lo ∈ irExp B (Fin.init s) :=
          hI_bounds lo (by change lo ∈ I.bounds; rw [hI]; simp)
        have hhi_mem : hi ∈ irExp B (Fin.init s) :=
          hI_bounds hi (by change hi ∈ I.bounds; rw [hI]; simp)
        have hlo_ev := eval_eq_some_irVal hlo_mem
        have hhi_ev := eval_eq_some_irVal hhi_mem
        obtain ⟨h1, h2, _⟩ := hI_sec_spec lo hi hI _ _ hlo_ev hhi_ev
        have hstr := (hsel_sector lo hi hI hlo_mem hhi_mem _ _ hlo_ev hhi_ev (h1.trans h2)).1
        exact strictChain_transport hs_base hana_base hconn_base.isPreconnected hSq hB_fiber
          hB_discr hE_mem hE_res hlo_mem hhi_mem hstr r hr
      have hI_sep : ∀ b ∈ B,
          (∀ ξ, I = .sec ξ →
            (∀ r ∈ S, ∀ y, ξ.eval r = some y → y ∈ realRoots b r) ∨
            (∀ r ∈ S, ∀ y, ξ.eval r = some y → y ∉ realRoots b r)) ∧
          (∀ r ∈ S, ∀ y ∈ realRoots b r,
            (∀ ξ, I = .lower ξ → ∀ v, ξ.eval r = some v → y ≤ v) ∧
            (∀ ξ, I = .upper ξ → ∀ v, ξ.eval r = some v → v ≤ y) ∧
            (∀ lo hi, I = .sector lo hi → ∀ u v, lo.eval r = some u → hi.eval r = some v →
              y ≤ u ∨ v ≤ y) ∧
            (I = .univ → False)) := by
        intro b hb
        constructor
        · intro ξ hI
          have hξ_mem : ξ ∈ irExp B (Fin.init s) :=
            hI_bounds ξ (by change ξ ∈ I.bounds; rw [hI]; simp)
          have hξ_ev := eval_eq_some_irVal hξ_mem
          by_cases hhit : ∃ ξ' ∈ irExp B (Fin.init s), ξ'.poly = b ∧
              ξ'.eval (Fin.init s) = some (irVal (Fin.init s) ξ)
          · left
            obtain ⟨ξ', hξ'_mem, hξ'p, hξ'ev⟩ := hhit
            have heqch := (hsel_sec ξ hI hξ_mem ξ' hξ'_mem _ _ hξ_ev hξ'ev).1 rfl
            intro r hr y hy
            have hy' := eqChain_transport hs_base hana_base hconn_base.isPreconnected hSq hB_fiber
              hB_discr hE_mem hE_res hξ_mem heqch r hr y hy
            exact hξ'p ▸ (IndexedRootExpr.mem_realRoots_of_eval_eq_some hy').2
          · right
            intro r hr y hy hyrt
            obtain ⟨ξ', hξ'_mem, hξ'p, hξ'r⟩ := exists_irExp_of_mem_realRoots hb hs_base hr
              (hB_fiber b hb).1 (hB_delin b hb) hyrt
            have hξ'ev := eval_eq_some_irVal hξ'_mem
            rcases lt_trichotomy (irVal (Fin.init s) ξ') (irVal (Fin.init s) ξ) with
              hlt | heq | hgt
            · have hstr := (hsel_sec ξ hI hξ_mem ξ' hξ'_mem _ _ hξ_ev hξ'ev).2.1 hlt
              obtain ⟨u₁, u₂, hu₁, hu₂, hult⟩ := strictChain_transport hs_base hana_base
                hconn_base.isPreconnected hSq hB_fiber hB_discr hE_mem hE_res hξ'_mem hξ_mem
                hstr r hr
              rw [hξ'r] at hu₁
              rw [hy] at hu₂
              rw [← Option.some.inj hu₁, ← Option.some.inj hu₂] at hult
              exact lt_irrefl y hult
            · exact hhit ⟨ξ', hξ'_mem, hξ'p, heq ▸ hξ'ev⟩
            · have hstr := (hsel_sec ξ hI hξ_mem ξ' hξ'_mem _ _ hξ_ev hξ'ev).2.2 hgt
              obtain ⟨u₁, u₂, hu₁, hu₂, hult⟩ := strictChain_transport hs_base hana_base
                hconn_base.isPreconnected hSq hB_fiber hB_discr hE_mem hE_res hξ_mem hξ'_mem
                hstr r hr
              rw [hy] at hu₁
              rw [hξ'r] at hu₂
              rw [← Option.some.inj hu₁, ← Option.some.inj hu₂] at hult
              exact lt_irrefl y hult
        · intro r hr y hyrt
          obtain ⟨ξ', hξ'_mem, _, hξ'r⟩ := exists_irExp_of_mem_realRoots hb hs_base hr
            (hB_fiber b hb).1 (hB_delin b hb) hyrt
          have hξ'ev := eval_eq_some_irVal hξ'_mem
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro ξ hI v hv
            have hξ_mem : ξ ∈ irExp B (Fin.init s) :=
              hI_bounds ξ (by change ξ ∈ I.bounds; rw [hI]; simp)
            have hξ_ev := eval_eq_some_irVal hξ_mem
            have hle := hI_lower ξ hI ξ' hξ'_mem _ _ hξ_ev hξ'ev
            have hwk := hsel_low ξ hI hξ_mem ξ' hξ'_mem _ _ hξ_ev hξ'ev hle
            exact weakChain_transport hs_base hana_base hconn_base.isPreconnected hSq hB_fiber
              hB_discr hE_mem hE_res hξ'_mem hwk r hr y v hξ'r hv
          · intro ξ hI v hv
            have hξ_mem : ξ ∈ irExp B (Fin.init s) :=
              hI_bounds ξ (by change ξ ∈ I.bounds; rw [hI]; simp)
            have hξ_ev := eval_eq_some_irVal hξ_mem
            have hle := hI_upper ξ hI ξ' hξ'_mem _ _ hξ_ev hξ'ev
            have hwk := hsel_upp ξ hI hξ_mem ξ' hξ'_mem _ _ hξ_ev hξ'ev hle
            exact weakChain_transport hs_base hana_base hconn_base.isPreconnected hSq hB_fiber
              hB_discr hE_mem hE_res hξ_mem hwk r hr v y hv hξ'r
          · intro lo hi hI u v hu hv
            have hlo_mem : lo ∈ irExp B (Fin.init s) :=
              hI_bounds lo (by change lo ∈ I.bounds; rw [hI]; simp)
            have hhi_mem : hi ∈ irExp B (Fin.init s) :=
              hI_bounds hi (by change hi ∈ I.bounds; rw [hI]; simp)
            have hlo_ev := eval_eq_some_irVal hlo_mem
            have hhi_ev := eval_eq_some_irVal hhi_mem
            obtain ⟨h1, h2, hside⟩ := hI_sec_spec lo hi hI _ _ hlo_ev hhi_ev
            have hchains := (hsel_sector lo hi hI hlo_mem hhi_mem _ _ hlo_ev hhi_ev
              (h1.trans h2)).2 ξ' hξ'_mem _ hξ'ev
            rcases hside ξ' hξ'_mem _ hξ'ev with hle | hge
            · exact Or.inl (weakChain_transport hs_base hana_base hconn_base.isPreconnected hSq
                hB_fiber hB_discr hE_mem hE_res hξ'_mem (hchains.1 hle) r hr y u hξ'r hu)
            · exact Or.inr (weakChain_transport hs_base hana_base hconn_base.isPreconnected hSq
                hB_fiber hB_discr hE_mem hE_res hhi_mem (hchains.2 hge) r hr v y hv hξ'r)
          · intro hI
            have hempty := hI_univ hI
            rw [hempty] at hξ'_mem
            exact Finset.notMem_empty _ hξ'_mem
      obtain ⟨hmem_snoc, hcell_E, hsemi_E, ⟨e, -, hana_E⟩, htop_ord⟩ :=
        lift_symbolicInterval_correct hs_base hconn_base hsemi_base hana_base hSq hcontent
          hB_null hB_coeff hB_discr I ht_mem hI_bounds hI_sector hI_sep
      have hsnoc_eq : Fin.snoc (Fin.init s) (s (Fin.last j)) = s := Fin.snoc_init_self s
      rw [SymbolicCell.toSet_snoc]
      refine ⟨hsnoc_eq ▸ hmem_snoc, hcell_E, hsemi_E, ⟨e, hana_E⟩, fun p hp ↦ ?_⟩
      by_cases htop : IsTopLevel p
      · exact htop_ord p (mem_topPolys_iff.mpr ⟨hp, htop⟩)
      · have hq_mem : (toUnivPoly j p).coeff 0 ∈ P_next :=
          Finset.mem_union_left _ (mem_lowerPolys_iff.mpr
            (by rwa [embedPoly_coeff_zero_of_not_isTopLevel htop]))
        have hq_ord : IsOrderInvariantOn ((toUnivPoly j p).coeff 0) S := (hord_next _ hq_mem).1
        have hp_ord : IsOrderInvariantOn p
            {v : Fin (j + 1) → ℝ | Fin.init v ∈ S ∧ v (Fin.last j) ∈ I.eval (Fin.init v)} := by
          rw [isOrderInvariantOn_iff]
          intro v hv w hw
          rw [← embedPoly_coeff_zero_of_not_isTopLevel htop, polyOrder_embedPoly,
            polyOrder_embedPoly, prefixVec_succ_eq_init, prefixVec_succ_eq_init]
          exact (isOrderInvariantOn_iff.mp hq_ord) (Fin.init v) hv.1 (Fin.init w) hw.1
        exact ⟨hp_ord, hp_ord.isSignInvariantOn (isCell_iff.mp hcell_E).isPreconnected⟩

/-- Correctness of Algorithm 1 (`levelwise-scc(P, s)`): for any sound `ResultantSelector`, finite
`P ⊆ ℚ[x₁, …, xᵢ]`, and `s ∈ ℝⁱ`, if `levelwiseSCC sel P s = some cell`, then `cell.toSet` solves
the Single Cell Construction problem (Definition 1) for `(P, s)`. -/
theorem levelwiseSCC_correct {sel : ResultantSelector} (hsel : sel.IsSound) {i : ℕ}
    {P : Finset (Poly i)} {s : Fin i → ℝ} {cell : SymbolicCell i}
    (hres : levelwiseSCC sel P s = some cell) :
    IsSCCSolution P s cell.toSet := by
  obtain ⟨hs, hcell, hsemi, -, hord⟩ := levelwiseSCC_correct_aux hsel hres
  exact isSCCSolution_iff.mpr
    ⟨hcell, hsemi, hs, isSignInvariantSet_iff.mpr fun p hp ↦ (hord p hp).2⟩

/-! ### Algorithm 2 (`apx-scc`) and Theorem 1 (Correctness, `main.tex:643-686`) -/

/-- Oracle parameterizing Algorithm 2 (`algo:apx`, `main.tex:643-658`): at each level `j + 1`,
`criteria` decides whether to insert auxiliary polynomials and `polys` computes the finite set of
auxiliary polynomials `apx-polys(P_j, s_{[j]}) ⊆ ℚ[x₁, …, xⱼ₊₁]`. -/
structure ApxOracle where
  /-- Decision predicate `apx-criteria(P_j, s_{[j]})` (`main.tex:653`). -/
  criteria : {j : ℕ} → Finset (Poly (j + 1)) → (Fin (j + 1) → ℝ) → Bool
  /-- Auxiliary polynomial generator `apx-polys(P_j, s_{[j]})` (`main.tex:653`). -/
  polys : {j : ℕ} → Finset (Poly (j + 1)) → (Fin (j + 1) → ℝ) → Finset (Poly (j + 1))

/-- Algorithm 2 (`algo:apx`, `main.tex:643-658`) instrumented to return both the constructed
symbolic cell (or `none` on nullification) and the accumulated set `Q = Q₁ ∪ … ∪ Qᵢ` of all
auxiliary polynomials added across levels (`main.tex:678`). -/
noncomputable def apxSCCWithQ (sel : ResultantSelector) (oracle : ApxOracle) :
    {i : ℕ} → Finset (Poly i) → (Fin i → ℝ) → Option (SymbolicCell i) × Finset (Poly i)
  | 0, _, _ => (some .nil, ∅)
  | j + 1, P, s => by
      classical
      let P_top := topPolys P
      exact if ∃ p ∈ P_top, IsNullified p (Fin.init s) then
        (none, ∅)
      else
        let Q_top : Finset (Poly (j + 1)) :=
          if oracle.criteria P_top s then oracle.polys P_top s else ∅
        let P' := P ∪ Q_top
        let P'_top := topPolys P'
        if ∃ p ∈ P'_top, IsNullified p (Fin.init s) then
          (none, Q_top)
        else
          let B := squarefreeBasis P'_top
          let I := selectInterval B s
          let P_next := lowerPolys P' ∪ levelwiseProjection sel P'_top (Fin.init s) I
          let recRes := apxSCCWithQ sel oracle P_next (Fin.init s)
          (recRes.1.map (·.snoc I), Q_top ∪ recRes.2.image (embedPoly (Nat.le_succ j)))

/-- Algorithm 2 (`algo:apx`, `main.tex:643-658`): `apx-scc(P, s)`. -/
noncomputable def apxSCC (sel : ResultantSelector) (oracle : ApxOracle) {i : ℕ}
    (P : Finset (Poly i)) (s : Fin i → ℝ) : Option (SymbolicCell i) :=
  (apxSCCWithQ sel oracle P s).1

/-- The accumulated set `Q = Q₁ ∪ … ∪ Qᵢ` of auxiliary polynomials added by `apx-scc(P, s)`
(`main.tex:678`). -/
noncomputable def apxAddedPolys (sel : ResultantSelector) (oracle : ApxOracle) {i : ℕ}
    (P : Finset (Poly i)) (s : Fin i → ℝ) : Finset (Poly i) :=
  (apxSCCWithQ sel oracle P s).2

/-- Top-level auxiliary polynomials added when `oracle.criteria` fires lie in `apxAddedPolys`. -/
theorem subset_apxAddedPolys_of_criteria (sel : ResultantSelector) (oracle : ApxOracle) {j : ℕ}
    {P : Finset (Poly (j + 1))} {s : Fin (j + 1) → ℝ}
    (hnull : ¬ ∃ p ∈ topPolys P, IsNullified p (Fin.init s))
    (hcrit : oracle.criteria (topPolys P) s = true) :
    oracle.polys (topPolys P) s ⊆ apxAddedPolys sel oracle P s := by
  classical
  unfold apxAddedPolys apxSCCWithQ
  simp only [hnull, ↓reduceIte, hcrit]; split_ifs <;> simp

/-- Equation lemma for `apxSCC` at dimension `0`. -/
@[simp]
theorem apxSCC_zero (sel : ResultantSelector) (oracle : ApxOracle) (P : Finset (Poly 0))
    (s : Fin 0 → ℝ) : apxSCC sel oracle P s = some .nil := (rfl)

/-- Equation lemma for `apxSCC` at dimension `j + 1` when an input top-level polynomial is
nullified. -/
theorem apxSCC_succ_of_nullified (sel : ResultantSelector) (oracle : ApxOracle) {j : ℕ}
    (P : Finset (Poly (j + 1))) (s : Fin (j + 1) → ℝ)
    (hnull : ∃ p ∈ topPolys P, IsNullified p (Fin.init s)) :
    apxSCC sel oracle P s = none := by
  classical
  unfold apxSCC apxSCCWithQ
  simp [hnull]

/-- Equation lemma for `apxSCC` at dimension `j + 1` when no input top-level polynomial is
nullified, exposing the extended polynomial set `P' = P ∪ Q_top`. -/
theorem apxSCC_succ_of_not_nullified (sel : ResultantSelector) (oracle : ApxOracle) {j : ℕ}
    (P : Finset (Poly (j + 1))) (s : Fin (j + 1) → ℝ)
    (hnull : ¬ ∃ p ∈ topPolys P, IsNullified p (Fin.init s)) :
    apxSCC sel oracle P s = by
      classical
      let Q_top := if oracle.criteria (topPolys P) s then oracle.polys (topPolys P) s else ∅
      let P' := P ∪ Q_top
      exact if ∃ p ∈ topPolys P', IsNullified p (Fin.init s) then none
      else
        let I := selectInterval (squarefreeBasis (topPolys P')) s
        let P_next := lowerPolys P' ∪ levelwiseProjection sel (topPolys P') (Fin.init s) I
        (apxSCC sel oracle P_next (Fin.init s)).map (·.snoc I) := by
  classical
  conv_lhs => unfold apxSCC apxSCCWithQ
  dsimp only
  simp only [hnull, ↓reduceIte]
  split_ifs <;> rfl

/-- Simulation lemma (`main.tex:676-686`): whenever `apxSCC sel oracle P s` succeeds with `cell`,
`levelwiseSCC sel (P ∪ apxAddedPolys sel oracle P s) s` yields the exact same `cell`. -/
theorem apxSCC_eq_levelwiseSCC_union (sel : ResultantSelector) (oracle : ApxOracle) :
    ∀ {i : ℕ} {P : Finset (Poly i)} {s : Fin i → ℝ} {cell : SymbolicCell i},
      apxSCC sel oracle P s = some cell →
      levelwiseSCC sel (P ∪ apxAddedPolys sel oracle P s) s = some cell
  | 0, _, _, cell, _ => by
    cases cell with
    | nil => rfl
  | j + 1, P, s, cell, hres => by
    classical
    unfold apxSCC at hres
    unfold apxAddedPolys
    unfold apxSCCWithQ at hres ⊢
    dsimp only at hres ⊢
    by_cases hnull1 : ∃ p ∈ topPolys P, IsNullified p (Fin.init s)
    · simp [hnull1] at hres
    simp only [hnull1, ↓reduceIte] at hres ⊢
    set Q_top : Finset (Poly (j + 1)) :=
      if oracle.criteria (topPolys P) s then oracle.polys (topPolys P) s else ∅
    set P' := P ∪ Q_top
    by_cases hnull2 : ∃ p ∈ topPolys P', IsNullified p (Fin.init s)
    · simp [hnull2] at hres
    simp only [hnull2, ↓reduceIte] at hres ⊢
    set B := squarefreeBasis (topPolys P')
    set I := selectInterval B s
    set P_next := lowerPolys P' ∪ levelwiseProjection sel (topPolys P') (Fin.init s) I
    set recRes := apxSCCWithQ sel oracle P_next (Fin.init s)
    cases hrec : recRes.1 with
    | none => simp [hrec] at hres
    | some base =>
      simp only [hrec, Option.map_some, Option.some.injEq] at hres
      subst hres
      have hih : levelwiseSCC sel (P_next ∪ recRes.2) (Fin.init s) = some base :=
        apxSCC_eq_levelwiseSCC_union sel oracle (P := P_next) (s := Fin.init s) hrec
      have hunion_assoc : P ∪ (Q_top ∪ recRes.2.image (embedPoly (Nat.le_succ j))) =
          P' ∪ recRes.2.image (embedPoly (Nat.le_succ j)) := by
        simp [P', Finset.union_assoc]
      rw [hunion_assoc]
      have htop_eq : topPolys (P' ∪ recRes.2.image (embedPoly (Nat.le_succ j))) =
          topPolys P' := by
        rw [topPolys_union, topPolys_image_embedPoly, Finset.union_empty]
      have hlow_eq : lowerPolys (P' ∪ recRes.2.image (embedPoly (Nat.le_succ j))) =
          lowerPolys P' ∪ recRes.2 := by
        rw [lowerPolys_union, lowerPolys_image_embedPoly]
      unfold levelwiseSCC
      dsimp only
      simp only [htop_eq, hnull2, ↓reduceIte, hlow_eq]
      have hnext_eq : lowerPolys P' ∪ recRes.2 ∪
          levelwiseProjection sel (topPolys P') (Fin.init s) I = P_next ∪ recRes.2 := by
        ext q
        simp only [P_next, Finset.mem_union]
        tauto
      rw [hnext_eq, hih]
      rfl

/-- **Theorem 1 (Correctness, `main.tex:672-675`)**: Let `P ⊂ ℚ[x₁, …, xᵢ]` be finite and
`s ∈ ℝⁱ`. If `apx-scc(P, s)` yields the cell `S = cell.toSet ⊆ ℝⁱ`, then `S` solves SCC
(Definition 1) for `(P, s)` — in particular, `s ∈ S`, `S` is a connected semialgebraic cell, and
every `p ∈ P` is sign-invariant over `S`. -/
theorem apxSCC_correct {sel : ResultantSelector} (hsel : sel.IsSound) (oracle : ApxOracle)
    {i : ℕ} {P : Finset (Poly i)} {s : Fin i → ℝ} {cell : SymbolicCell i}
    (hres : apxSCC sel oracle P s = some cell) :
    IsSCCSolution P s cell.toSet := by
  have hsim := apxSCC_eq_levelwiseSCC_union sel oracle hres
  obtain ⟨hcell, hsemi, hs, hsign⟩ := isSCCSolution_iff.mp (levelwiseSCC_correct hsel hsim)
  exact isSCCSolution_iff.mpr ⟨hcell, hsemi, hs, hsign.mono_polys Finset.subset_union_left⟩

/-! ### Under-Approximation Geometry (`main.tex:660-664`) -/

/-- Any cell computed by `levelwiseSCC` is contained in the maximal sign-invariant cell `S_max`
(`main.tex:662`). -/
theorem levelwiseSCC_subset_maximalSignInvariantCell {sel : ResultantSelector} (hsel : sel.IsSound)
    {i : ℕ} {P : Finset (Poly i)} {s : Fin i → ℝ} {cell : SymbolicCell i}
    (hres : levelwiseSCC sel P s = some cell) :
    cell.toSet ⊆ maximalSignInvariantCell P s := by
  obtain ⟨hcell, -, hs, hsign⟩ := isSCCSolution_iff.mp (levelwiseSCC_correct hsel hres)
  exact subset_maximalSignInvariantCell (isCell_iff.mp hcell) hs hsign

/-- Any cell computed by `apxSCC` is contained in the maximal sign-invariant cell `S_max`
(`main.tex:662`). -/
theorem apxSCC_subset_maximalSignInvariantCell {sel : ResultantSelector} (hsel : sel.IsSound)
    (oracle : ApxOracle) {i : ℕ} {P : Finset (Poly i)} {s : Fin i → ℝ} {cell : SymbolicCell i}
    (hres : apxSCC sel oracle P s = some cell) :
    cell.toSet ⊆ maximalSignInvariantCell P s := by
  obtain ⟨hcell, -, hs, hsign⟩ := isSCCSolution_iff.mp (apxSCC_correct hsel oracle hres)
  exact subset_maximalSignInvariantCell (isCell_iff.mp hcell) hs hsign

/-- Strict under-approximation (`main.tex:663`): if `apxSCC` adds an auxiliary polynomial
`q ∈ apxAddedPolys sel oracle P s` that does not vanish at `s` but has a root inside
`maximalSignInvariantCell P s`, then the approximated cell `S'` is a strict subset `S' ⊂ S_max`. -/
theorem apxSCC_ssubset_maximalSignInvariantCell {sel : ResultantSelector} (hsel : sel.IsSound)
    (oracle : ApxOracle) {i : ℕ} {P : Finset (Poly i)} {s : Fin i → ℝ} {cell : SymbolicCell i}
    (hres : apxSCC sel oracle P s = some cell)
    {q : Poly i} (hq : q ∈ apxAddedPolys sel oracle P s) (hqs : evalReal q s ≠ 0)
    {r : Fin i → ℝ} (hr : r ∈ maximalSignInvariantCell P s) (hqr : evalReal q r = 0) :
    cell.toSet ⊂ maximalSignInvariantCell P s := by
  refine ⟨apxSCC_subset_maximalSignInvariantCell hsel oracle hres, ?_⟩
  intro hsub
  obtain ⟨-, -, hsQ, hsignQ⟩ :=
    isSCCSolution_iff.mp (levelwiseSCC_correct hsel (apxSCC_eq_levelwiseSCC_union sel oracle hres))
  have hsignq := isSignInvariantOn_iff.mp
    ((isSignInvariantSet_iff.mp hsignQ) q (Finset.mem_union_right _ hq))
  have hsr : SignType.sign (evalReal q r) = SignType.sign (evalReal q s) :=
    (TauCeti.signInvariant_def.mp hsignq) r (hsub hr) s hsQ
  rw [hqr] at hsr
  exact hqs (sign_eq_zero_iff.mp (hsr.symm.trans sign_zero))

end Papers.arxiv_2512_14269
