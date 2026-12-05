module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Borui Miao, Yi Zhu, "Zero-energy Edge
   States of Tight-Binding Models for Generalized Honeycomb-Structured Materials",
   arXiv:2504.09565 (v2), https://arxiv.org/abs/2504.09565. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_09565.Lattice

/-!
# Type-I and Type-II Interface Configurations and Hopping Coefficients

Coordinate frames, half-lattice partitions $\mathbb{GH}_{\pm}$, interior and interface boundary
characterizations, and piecewise-constant hopping coefficients for Type-I (zigzag) and Type-II
(armchair) interfaces in Borui Miao and Yi Zhu, *Zero-energy Edge States of Tight-Binding Models
for Generalized Honeycomb-Structured Materials* (`arXiv:2504.09565v2`,
`Manuscript_rev2.tex`, Subsection 2.3).

## Main declarations

* `Papers.«arxiv-2504.09565».typeICoordEquiv`, `Papers.«arxiv-2504.09565».typeIICoordEquiv`:
  interface coordinate frame equivalences for Type-I ($\mathbf{v}_{\alpha,\mathrm{I}} =
  \mathring{\mathbf{v}}_\alpha - \mathring{\mathbf{v}}_\beta$) and Type-II
  ($\mathbf{v}_{\alpha,\mathrm{II}} = \mathring{\mathbf{v}}_\alpha + \mathring{\mathbf{v}}_\beta$).
* `Papers.«arxiv-2504.09565».ghPlusI`, `Papers.«arxiv-2504.09565».ghPlusII`,
  `Papers.«arxiv-2504.09565».interiorSite`, `Papers.«arxiv-2504.09565».boundarySite`,
  `Papers.«arxiv-2504.09565».boundarySite_iff_intercell`: half-lattice decomposition and
  characterization of $\partial(\mathbb{GH}_{\pm})$.
* `Papers.«arxiv-2504.09565».aI`–`dI`, `Papers.«arxiv-2504.09565».aII`–`dII`,
  `Papers.«arxiv-2504.09565».interfaceBound`, `Papers.«arxiv-2504.09565».typeIHoppingA`–`D`,
  `Papers.«arxiv-2504.09565».typeIIHoppingA`–`D`: 1D and 2D interface hopping coefficients and
  verification against the geometric boundary (`typeIHopping_matches_interface`,
  `typeIIHopping_matches_interface`).

## Source correspondence

Corresponds to `Manuscript_rev2.tex`, Subsection 2.3 (`L244–302`,
`L326–347`, `L359–381`, `\label{eqn:CoefI}`, `\label{eqn:CoefII}`).

## Formalization notes

None in Subsection 2.3.
-/

public section

noncomputable section

namespace Papers.arxiv_2504_09565

/-! ### 1. Interface basis equivalences and boundary characterization -/

/-- Type-I interface basis equivalence `(m, n) ↦ m(v_α - v_β) + n v_β = (m, n - m)`. -/
def typeICoordEquiv : ℤ × ℤ ≃ ℤ × ℤ where
  toFun mn := (mn.1, mn.2 - mn.1)
  invFun pq := (pq.1, pq.1 + pq.2)
  left_inv mn := by ext <;> simp
  right_inv pq := by ext <;> simp

@[simp]
theorem typeICoordEquiv_apply (mn : ℤ × ℤ) :
    typeICoordEquiv mn = (mn.1, mn.2 - mn.1) := by
  rw [typeICoordEquiv]; rfl

@[simp]
theorem typeICoordEquiv_symm_apply (pq : ℤ × ℤ) :
    typeICoordEquiv.symm pq = (pq.1, pq.1 + pq.2) := by
  rw [typeICoordEquiv]; rfl

/-- Type-II interface basis equivalence `(m, n) ↦ m(v_α + v_β) + n v_β = (m, m + n)`. -/
def typeIICoordEquiv : ℤ × ℤ ≃ ℤ × ℤ where
  toFun mn := (mn.1, mn.1 + mn.2)
  invFun pq := (pq.1, pq.2 - pq.1)
  left_inv mn := by ext <;> simp
  right_inv pq := by ext <;> simp

@[simp]
theorem typeIICoordEquiv_apply (mn : ℤ × ℤ) :
    typeIICoordEquiv mn = (mn.1, mn.1 + mn.2) := by
  rw [typeIICoordEquiv]; rfl

@[simp]
theorem typeIICoordEquiv_symm_apply (pq : ℤ × ℤ) :
    typeIICoordEquiv.symm pq = (pq.1, pq.2 - pq.1) := by
  rw [typeIICoordEquiv]; rfl

/-- Upper half-lattice $\mathbb{GH}_+$ for Type-I interface (`n ≥ 0` in `(m, n)` coordinates). -/
def ghPlusI : Set (Fin 6 × (ℤ × ℤ)) :=
  {x | 0 ≤ (typeICoordEquiv.symm x.2).2}

@[simp]
theorem mem_ghPlusI_iff (x : Fin 6 × (ℤ × ℤ)) :
    x ∈ ghPlusI ↔ 0 ≤ (typeICoordEquiv.symm x.2).2 := by
  rw [ghPlusI]
  rfl

/-- Decidability of membership in the Type-I upper half-lattice `ghPlusI`. -/
instance instDecidableMemGhPlusI (x : Fin 6 × (ℤ × ℤ)) : Decidable (x ∈ ghPlusI) :=
  decidable_of_iff (0 ≤ (typeICoordEquiv.symm x.2).2) (mem_ghPlusI_iff x).symm

/-- Upper half-lattice $\mathbb{GH}_+$ for Type-II interface (`n ≥ 0` in `(m, n)` coordinates). -/
def ghPlusII : Set (Fin 6 × (ℤ × ℤ)) :=
  {x | 0 ≤ (typeIICoordEquiv.symm x.2).2}

@[simp]
theorem mem_ghPlusII_iff (x : Fin 6 × (ℤ × ℤ)) :
    x ∈ ghPlusII ↔ 0 ≤ (typeIICoordEquiv.symm x.2).2 := by
  rw [ghPlusII]
  rfl

/-- Decidability of membership in the Type-II upper half-lattice `ghPlusII`. -/
instance instDecidableMemGhPlusII (x : Fin 6 × (ℤ × ℤ)) : Decidable (x ∈ ghPlusII) :=
  decidable_of_iff (0 ≤ (typeIICoordEquiv.symm x.2).2) (mem_ghPlusII_iff x).symm

/-- Interior site predicate `ω ∈ int(GH_±)` (`N_ω ⊆ GH_±` when `ω ∈ GH_±`, or `N_ω ⊆ GH_∓`). -/
def interiorSite (S : Set (Fin 6 × (ℤ × ℤ))) (j : Fin 6) (p : ℤ × ℤ) : Prop :=
  ((j, p) ∈ S ∧ ∀ q ∈ nearestNeighbors j p, q ∈ S) ∨
    ((j, p) ∉ S ∧ ∀ q ∈ nearestNeighbors j p, q ∉ S)

theorem interiorSite_iff (S : Set (Fin 6 × (ℤ × ℤ))) (j : Fin 6) (p : ℤ × ℤ) :
    interiorSite S j p ↔
      ((j, p) ∈ S ∧ ∀ q ∈ nearestNeighbors j p, q ∈ S) ∨
        ((j, p) ∉ S ∧ ∀ q ∈ nearestNeighbors j p, q ∉ S) := by
  rw [interiorSite]

/-- Boundary site predicate `ω ∈ ∂(GH_±)`. -/
def boundarySite (S : Set (Fin 6 × (ℤ × ℤ))) (j : Fin 6) (p : ℤ × ℤ) : Prop :=
  ¬ interiorSite S j p

theorem boundarySite_iff (S : Set (Fin 6 × (ℤ × ℤ))) (j : Fin 6) (p : ℤ × ℤ) :
    boundarySite S j p ↔ ¬ interiorSite S j p := by
  rw [boundarySite]

/-- Because half-spaces `ghPlusI` and `ghPlusII` consist of whole unit cells, a site lies on the
interface boundary iff its intercell neighbor lies in the opposite half-space. -/
theorem boundarySite_iff_intercell (S : Set (Fin 6 × (ℤ × ℤ)))
    (hcell : ∀ j₁ j₂ p, (j₁, p) ∈ S ↔ (j₂, p) ∈ S) (j : Fin 6) (p : ℤ × ℤ) :
    boundarySite S j p ↔ ((j, p) ∈ S ↔ intercellNeighbor j p ∉ S) := by
  have hintra : ∀ q ∈ intracellNeighbors j p, (q ∈ S ↔ (j, p) ∈ S) := by
    intro q hq
    have hq2 : q.2 = p := by
      fin_cases j <;> simp only [intracellNeighbors_def, Finset.mem_insert,
        Finset.mem_singleton] at hq <;> rcases hq with rfl | rfl <;> rfl
    rw [← hq2]
    exact hcell q.1 j q.2
  rw [boundarySite_iff, interiorSite_iff, nearestNeighbors_eq_intra_union_inter]
  simp only [Finset.mem_union, Finset.mem_singleton]
  constructor
  · intro hnot
    by_cases hmem : (j, p) ∈ S
    · simp only [hmem, true_iff]
      intro hin
      apply hnot
      left
      refine ⟨hmem, fun q hq ↦ ?_⟩
      rcases hq with hq | rfl
      · exact (hintra q hq).mpr hmem
      · exact hin
    · simp only [hmem, false_iff, not_not]
      by_contra hout
      apply hnot
      right
      refine ⟨hmem, fun q hq ↦ ?_⟩
      rcases hq with hq | rfl
      · exact fun hqS ↦ hmem ((hintra q hq).mp hqS)
      · exact hout
  · intro hdiff
    by_cases hmem : (j, p) ∈ S
    · have hout : intercellNeighbor j p ∉ S := hdiff.mp hmem
      rintro (⟨_, h1⟩ | ⟨h2, _⟩)
      · exact hout (h1 _ (Or.inr rfl))
      · exact h2 hmem
    · have hin : intercellNeighbor j p ∈ S := by
        by_contra hout
        exact hmem (hdiff.mpr hout)
      rintro (⟨h1, _⟩ | ⟨_, h2⟩)
      · exact hmem h1
      · exact h2 _ (Or.inr rfl) hin

/-! ### 2. Type-I and Type-II hopping coefficients -/

/-- Hopping coefficient $a_{n,\mathrm{I}}$ (`eqn:CoefI`). -/
def aI (bPlus δPlus bMinus δMinus c : ℝ) (n : ℤ) : ℝ :=
  if 1 ≤ n then bPlus + δPlus else if n = 0 then c else bMinus + δMinus

/-- Unfolding lemma for `aI`. -/
theorem aI_def (bPlus δPlus bMinus δMinus c : ℝ) (n : ℤ) :
    aI bPlus δPlus bMinus δMinus c n =
      if 1 ≤ n then bPlus + δPlus else if n = 0 then c else bMinus + δMinus := by
  rw [aI]

@[simp]
theorem aI_of_one_le (bPlus δPlus bMinus δMinus c : ℝ) {n : ℤ} (hn : 1 ≤ n) :
    aI bPlus δPlus bMinus δMinus c n = bPlus + δPlus := by
  rw [aI_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd hn h

@[simp]
theorem aI_zero (bPlus δPlus bMinus δMinus c : ℝ) :
    aI bPlus δPlus bMinus δMinus c 0 = c := by
  simp [aI_def]

@[simp]
theorem aI_of_le_neg_one (bPlus δPlus bMinus δMinus c : ℝ) {n : ℤ} (hn : n ≤ -1) :
    aI bPlus δPlus bMinus δMinus c n = bMinus + δMinus := by
  rw [aI_def, ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_right_iff.mpr (fun h ↦ by omega)]

/-- Hopping coefficient $b_{n,\mathrm{I}}$ (`eqn:CoefI`). -/
def bI (bPlus bMinus : ℝ) (n : ℤ) : ℝ :=
  if 0 ≤ n then bPlus else bMinus

/-- Unfolding lemma for `bI`. -/
theorem bI_def (bPlus bMinus : ℝ) (n : ℤ) :
    bI bPlus bMinus n = if 0 ≤ n then bPlus else bMinus := by
  rw [bI]

@[simp]
theorem bI_of_nonneg (bPlus bMinus : ℝ) {n : ℤ} (hn : 0 ≤ n) :
    bI bPlus bMinus n = bPlus := by
  rw [bI_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd hn h

@[simp]
theorem bI_of_neg (bPlus bMinus : ℝ) {n : ℤ} (hn : n < 0) :
    bI bPlus bMinus n = bMinus := by
  rw [bI_def]; exact ite_eq_right_iff.mpr (not_le.mpr hn).elim

/-- Hopping coefficient $c_{n,\mathrm{I}} = a_{n+1,\mathrm{I}}$ (`eqn:CoefI`). -/
def cI (bPlus δPlus bMinus δMinus c : ℝ) (n : ℤ) : ℝ :=
  aI bPlus δPlus bMinus δMinus c (n + 1)

/-- Unfolding lemma for `cI`. -/
theorem cI_def (bPlus δPlus bMinus δMinus c : ℝ) (n : ℤ) :
    cI bPlus δPlus bMinus δMinus c n = aI bPlus δPlus bMinus δMinus c (n + 1) := by
  rw [cI]

@[simp]
theorem cI_of_nonneg (bPlus δPlus bMinus δMinus c : ℝ) {n : ℤ} (hn : 0 ≤ n) :
    cI bPlus δPlus bMinus δMinus c n = bPlus + δPlus := by
  rw [cI_def]
  exact aI_of_one_le _ _ _ _ _ (by omega)

@[simp]
theorem cI_neg_one (bPlus δPlus bMinus δMinus c : ℝ) :
    cI bPlus δPlus bMinus δMinus c (-1) = c := by
  simp [cI_def]

@[simp]
theorem cI_of_le_neg_two (bPlus δPlus bMinus δMinus c : ℝ) {n : ℤ} (hn : n ≤ -2) :
    cI bPlus δPlus bMinus δMinus c n = bMinus + δMinus := by
  rw [cI_def]
  exact aI_of_le_neg_one _ _ _ _ _ (by omega)

/-- Hopping coefficient $d_{n,\mathrm{I}}$ (`eqn:CoefI`). -/
def dI (bPlus δPlus bMinus δMinus : ℝ) (n : ℤ) : ℝ :=
  if 0 ≤ n then bPlus + δPlus else bMinus + δMinus

/-- Unfolding lemma for `dI`. -/
theorem dI_def (bPlus δPlus bMinus δMinus : ℝ) (n : ℤ) :
    dI bPlus δPlus bMinus δMinus n = if 0 ≤ n then bPlus + δPlus else bMinus + δMinus := by
  rw [dI]

@[simp]
theorem dI_of_nonneg (bPlus δPlus bMinus δMinus : ℝ) {n : ℤ} (hn : 0 ≤ n) :
    dI bPlus δPlus bMinus δMinus n = bPlus + δPlus := by
  rw [dI_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd hn h

@[simp]
theorem dI_of_neg (bPlus δPlus bMinus δMinus : ℝ) {n : ℤ} (hn : n < 0) :
    dI bPlus δPlus bMinus δMinus n = bMinus + δMinus := by
  rw [dI_def]; exact ite_eq_right_iff.mpr (not_le.mpr hn).elim

/-- Hopping coefficient $a_{n,\mathrm{II}}$ (`eqn:CoefII`). -/
def aII (bPlus δPlus bMinus δMinus c : ℝ) (n : ℤ) : ℝ :=
  if 0 ≤ n then bPlus + δPlus else if n = -1 then c else bMinus + δMinus

/-- Unfolding lemma for `aII`. -/
theorem aII_def (bPlus δPlus bMinus δMinus c : ℝ) (n : ℤ) :
    aII bPlus δPlus bMinus δMinus c n =
      if 0 ≤ n then bPlus + δPlus else if n = -1 then c else bMinus + δMinus := by
  rw [aII]

@[simp]
theorem aII_of_nonneg (bPlus δPlus bMinus δMinus c : ℝ) {n : ℤ} (hn : 0 ≤ n) :
    aII bPlus δPlus bMinus δMinus c n = bPlus + δPlus := by
  rw [aII_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd hn h

@[simp]
theorem aII_neg_one (bPlus δPlus bMinus δMinus c : ℝ) :
    aII bPlus δPlus bMinus δMinus c (-1) = c := by
  simp [aII_def]

@[simp]
theorem aII_of_le_neg_two (bPlus δPlus bMinus δMinus c : ℝ) {n : ℤ} (hn : n ≤ -2) :
    aII bPlus δPlus bMinus δMinus c n = bMinus + δMinus := by
  rw [aII_def, ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_right_iff.mpr (fun h ↦ by omega)]

/-- Hopping coefficient $b_{n,\mathrm{II}}$ (`eqn:CoefII`). -/
def bII (bPlus bMinus : ℝ) (n : ℤ) : ℝ :=
  if 0 ≤ n then bPlus else bMinus

/-- Unfolding lemma for `bII`. -/
theorem bII_def (bPlus bMinus : ℝ) (n : ℤ) :
    bII bPlus bMinus n = if 0 ≤ n then bPlus else bMinus := by
  rw [bII]

@[simp]
theorem bII_of_nonneg (bPlus bMinus : ℝ) {n : ℤ} (hn : 0 ≤ n) :
    bII bPlus bMinus n = bPlus := by
  rw [bII_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd hn h

@[simp]
theorem bII_of_neg (bPlus bMinus : ℝ) {n : ℤ} (hn : n < 0) :
    bII bPlus bMinus n = bMinus := by
  rw [bII_def]; exact ite_eq_right_iff.mpr (not_le.mpr hn).elim

/-- Hopping coefficient $c_{n,\mathrm{II}} = a_{n,\mathrm{II}}$ (`eqn:CoefII`). -/
def cII (bPlus δPlus bMinus δMinus c : ℝ) (n : ℤ) : ℝ :=
  aII bPlus δPlus bMinus δMinus c n

/-- Unfolding lemma for `cII`. -/
theorem cII_def (bPlus δPlus bMinus δMinus c : ℝ) (n : ℤ) :
    cII bPlus δPlus bMinus δMinus c n = aII bPlus δPlus bMinus δMinus c n := by
  rw [cII]

@[simp]
theorem cII_of_nonneg (bPlus δPlus bMinus δMinus c : ℝ) {n : ℤ} (hn : 0 ≤ n) :
    cII bPlus δPlus bMinus δMinus c n = bPlus + δPlus := by
  rw [cII_def]
  exact aII_of_nonneg _ _ _ _ _ hn

@[simp]
theorem cII_neg_one (bPlus δPlus bMinus δMinus c : ℝ) :
    cII bPlus δPlus bMinus δMinus c (-1) = c := by
  rw [cII_def]
  exact aII_neg_one _ _ _ _ _

@[simp]
theorem cII_of_le_neg_two (bPlus δPlus bMinus δMinus c : ℝ) {n : ℤ} (hn : n ≤ -2) :
    cII bPlus δPlus bMinus δMinus c n = bMinus + δMinus := by
  rw [cII_def]
  exact aII_of_le_neg_two _ _ _ _ _ hn

/-- Hopping coefficient $d_{n,\mathrm{II}}$ (`eqn:CoefII`). -/
def dII (bPlus δPlus bMinus δMinus c : ℝ) (n : ℤ) : ℝ :=
  if 0 ≤ n then bPlus + δPlus else if n = -1 ∨ n = -2 then c else bMinus + δMinus

/-- Unfolding lemma for `dII`. -/
theorem dII_def (bPlus δPlus bMinus δMinus c : ℝ) (n : ℤ) :
    dII bPlus δPlus bMinus δMinus c n =
      if 0 ≤ n then bPlus + δPlus else if n = -1 ∨ n = -2 then c else bMinus + δMinus := by
  rw [dII]

@[simp]
theorem dII_of_nonneg (bPlus δPlus bMinus δMinus c : ℝ) {n : ℤ} (hn : 0 ≤ n) :
    dII bPlus δPlus bMinus δMinus c n = bPlus + δPlus := by
  rw [dII_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd hn h

@[simp]
theorem dII_neg_one (bPlus δPlus bMinus δMinus c : ℝ) :
    dII bPlus δPlus bMinus δMinus c (-1) = c := by
  simp [dII_def]

@[simp]
theorem dII_neg_two (bPlus δPlus bMinus δMinus c : ℝ) :
    dII bPlus δPlus bMinus δMinus c (-2) = c := by
  simp [dII_def]

@[simp]
theorem dII_of_le_neg_three (bPlus δPlus bMinus δMinus c : ℝ) {n : ℤ} (hn : n ≤ -3) :
    dII bPlus δPlus bMinus δMinus c n = bMinus + δMinus := by
  rw [dII_def, ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_right_iff.mpr (fun h ↦ by omega)]

/-- Uniform bound constant `max (|b+| + |δ+|) (max (|b-| + |δ-|) |c|)` for interface hoppings. -/
def interfaceBound (bPlus δPlus bMinus δMinus c : ℝ) : ℝ :=
  max (|bPlus| + |δPlus|) (max (|bMinus| + |δMinus|) |c|)

theorem interfaceBound_def (bPlus δPlus bMinus δMinus c : ℝ) :
    interfaceBound bPlus δPlus bMinus δMinus c =
      max (|bPlus| + |δPlus|) (max (|bMinus| + |δMinus|) |c|) := by
  rw [interfaceBound]

theorem interfaceBound_nonneg (bPlus δPlus bMinus δMinus c : ℝ) :
    0 ≤ interfaceBound bPlus δPlus bMinus δMinus c := by
  rw [interfaceBound_def]
  exact le_trans (add_nonneg (abs_nonneg _) (abs_nonneg _)) (le_max_left _ _)

theorem abs_aI_le (bPlus δPlus bMinus δMinus c : ℝ) (n : ℤ) :
    |aI bPlus δPlus bMinus δMinus c n| ≤ interfaceBound bPlus δPlus bMinus δMinus c := by
  rw [aI_def, interfaceBound_def]
  split_ifs
  · exact (abs_add_le _ _).trans (le_max_left _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)
  · exact (abs_add_le _ _).trans ((le_max_left _ _).trans (le_max_right _ _))

theorem abs_bI_le (bPlus δPlus bMinus δMinus c : ℝ) (n : ℤ) :
    |bI bPlus bMinus n| ≤ interfaceBound bPlus δPlus bMinus δMinus c := by
  rw [bI_def, interfaceBound_def]
  split_ifs
  · exact (le_add_of_nonneg_right (abs_nonneg _)).trans (le_max_left _ _)
  · exact ((le_add_of_nonneg_right (abs_nonneg _)).trans (le_max_left _ _)).trans
      (le_max_right _ _)

theorem abs_cI_le (bPlus δPlus bMinus δMinus c : ℝ) (n : ℤ) :
    |cI bPlus δPlus bMinus δMinus c n| ≤ interfaceBound bPlus δPlus bMinus δMinus c := by
  rw [cI_def]
  exact abs_aI_le bPlus δPlus bMinus δMinus c (n + 1)

theorem abs_dI_le (bPlus δPlus bMinus δMinus c : ℝ) (n : ℤ) :
    |dI bPlus δPlus bMinus δMinus n| ≤ interfaceBound bPlus δPlus bMinus δMinus c := by
  rw [dI_def, interfaceBound_def]
  split_ifs
  · exact (abs_add_le _ _).trans (le_max_left _ _)
  · exact (abs_add_le _ _).trans ((le_max_left _ _).trans (le_max_right _ _))

theorem abs_aII_le (bPlus δPlus bMinus δMinus c : ℝ) (n : ℤ) :
    |aII bPlus δPlus bMinus δMinus c n| ≤ interfaceBound bPlus δPlus bMinus δMinus c := by
  rw [aII_def, interfaceBound_def]
  split_ifs
  · exact (abs_add_le _ _).trans (le_max_left _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)
  · exact (abs_add_le _ _).trans ((le_max_left _ _).trans (le_max_right _ _))

theorem abs_bII_le (bPlus δPlus bMinus δMinus c : ℝ) (n : ℤ) :
    |bII bPlus bMinus n| ≤ interfaceBound bPlus δPlus bMinus δMinus c := by
  rw [bII_def, ← bI_def]
  exact abs_bI_le bPlus δPlus bMinus δMinus c n

theorem abs_cII_le (bPlus δPlus bMinus δMinus c : ℝ) (n : ℤ) :
    |cII bPlus δPlus bMinus δMinus c n| ≤ interfaceBound bPlus δPlus bMinus δMinus c := by
  rw [cII_def]
  exact abs_aII_le bPlus δPlus bMinus δMinus c n

theorem abs_dII_le (bPlus δPlus bMinus δMinus c : ℝ) (n : ℤ) :
    |dII bPlus δPlus bMinus δMinus c n| ≤ interfaceBound bPlus δPlus bMinus δMinus c := by
  rw [dII_def, interfaceBound_def]
  split_ifs
  · exact (abs_add_le _ _).trans (le_max_left _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)
  · exact (abs_add_le _ _).trans ((le_max_left _ _).trans (le_max_right _ _))

/-- Type-I 2D hopping coefficient $a_\lambda$ on `ℤ × ℤ`. -/
def typeIHoppingA (bPlus δPlus bMinus δMinus c : ℝ) (p : ℤ × ℤ) : ℝ :=
  aI bPlus δPlus bMinus δMinus c (typeICoordEquiv.symm p).2

theorem typeIHoppingA_def (bPlus δPlus bMinus δMinus c : ℝ) (p : ℤ × ℤ) :
    typeIHoppingA bPlus δPlus bMinus δMinus c p =
      aI bPlus δPlus bMinus δMinus c (typeICoordEquiv.symm p).2 := by
  rw [typeIHoppingA]

/-- Type-I 2D hopping coefficient $b_\lambda$ on `ℤ × ℤ`. -/
def typeIHoppingB (bPlus bMinus : ℝ) (p : ℤ × ℤ) : ℝ :=
  bI bPlus bMinus (typeICoordEquiv.symm p).2

theorem typeIHoppingB_def (bPlus bMinus : ℝ) (p : ℤ × ℤ) :
    typeIHoppingB bPlus bMinus p = bI bPlus bMinus (typeICoordEquiv.symm p).2 := by
  rw [typeIHoppingB]

/-- Type-I 2D hopping coefficient $c_\lambda$ on `ℤ × ℤ`. -/
def typeIHoppingC (bPlus δPlus bMinus δMinus c : ℝ) (p : ℤ × ℤ) : ℝ :=
  cI bPlus δPlus bMinus δMinus c (typeICoordEquiv.symm p).2

theorem typeIHoppingC_def (bPlus δPlus bMinus δMinus c : ℝ) (p : ℤ × ℤ) :
    typeIHoppingC bPlus δPlus bMinus δMinus c p =
      cI bPlus δPlus bMinus δMinus c (typeICoordEquiv.symm p).2 := by
  rw [typeIHoppingC]

/-- Type-I 2D hopping coefficient $d_\lambda$ on `ℤ × ℤ`. -/
def typeIHoppingD (bPlus δPlus bMinus δMinus : ℝ) (p : ℤ × ℤ) : ℝ :=
  dI bPlus δPlus bMinus δMinus (typeICoordEquiv.symm p).2

theorem typeIHoppingD_def (bPlus δPlus bMinus δMinus : ℝ) (p : ℤ × ℤ) :
    typeIHoppingD bPlus δPlus bMinus δMinus p =
      dI bPlus δPlus bMinus δMinus (typeICoordEquiv.symm p).2 := by
  rw [typeIHoppingD]

/-- Type-II 2D hopping coefficient $a_\lambda$ on `ℤ × ℤ`. -/
def typeIIHoppingA (bPlus δPlus bMinus δMinus c : ℝ) (p : ℤ × ℤ) : ℝ :=
  aII bPlus δPlus bMinus δMinus c (typeIICoordEquiv.symm p).2

theorem typeIIHoppingA_def (bPlus δPlus bMinus δMinus c : ℝ) (p : ℤ × ℤ) :
    typeIIHoppingA bPlus δPlus bMinus δMinus c p =
      aII bPlus δPlus bMinus δMinus c (typeIICoordEquiv.symm p).2 := by
  rw [typeIIHoppingA]

/-- Type-II 2D hopping coefficient $b_\lambda$ on `ℤ × ℤ`. -/
def typeIIHoppingB (bPlus bMinus : ℝ) (p : ℤ × ℤ) : ℝ :=
  bII bPlus bMinus (typeIICoordEquiv.symm p).2

theorem typeIIHoppingB_def (bPlus bMinus : ℝ) (p : ℤ × ℤ) :
    typeIIHoppingB bPlus bMinus p = bII bPlus bMinus (typeIICoordEquiv.symm p).2 := by
  rw [typeIIHoppingB]

/-- Type-II 2D hopping coefficient $c_\lambda$ on `ℤ × ℤ`. -/
def typeIIHoppingC (bPlus δPlus bMinus δMinus c : ℝ) (p : ℤ × ℤ) : ℝ :=
  cII bPlus δPlus bMinus δMinus c (typeIICoordEquiv.symm p).2

theorem typeIIHoppingC_def (bPlus δPlus bMinus δMinus c : ℝ) (p : ℤ × ℤ) :
    typeIIHoppingC bPlus δPlus bMinus δMinus c p =
      cII bPlus δPlus bMinus δMinus c (typeIICoordEquiv.symm p).2 := by
  rw [typeIIHoppingC]

/-- Type-II 2D hopping coefficient $d_\lambda$ on `ℤ × ℤ`. -/
def typeIIHoppingD (bPlus δPlus bMinus δMinus c : ℝ) (p : ℤ × ℤ) : ℝ :=
  dII bPlus δPlus bMinus δMinus c (typeIICoordEquiv.symm p).2

theorem typeIIHoppingD_def (bPlus δPlus bMinus δMinus c : ℝ) (p : ℤ × ℤ) :
    typeIIHoppingD bPlus δPlus bMinus δMinus c p =
      dII bPlus δPlus bMinus δMinus c (typeIICoordEquiv.symm p).2 := by
  rw [typeIIHoppingD]

/-- Geometric check: `typeIHoppingA/C` equal `c` precisely when the corresponding bond crosses
`ghPlusI`, and `b_± + δ_±` inside `ghPlusI` / `ghMinusI`. -/
theorem typeIHopping_matches_interface (bPlus δPlus bMinus δMinus c : ℝ) (p : ℤ × ℤ) :
    (typeIHoppingA bPlus δPlus bMinus δMinus c p =
      if ((0 : Fin 6), p) ∈ ghPlusI ↔ intercellNeighbor 0 p ∉ ghPlusI then c
      else if ((0 : Fin 6), p) ∈ ghPlusI then bPlus + δPlus else bMinus + δMinus) ∧
    (typeIHoppingC bPlus δPlus bMinus δMinus c p =
      if ((2 : Fin 6), p) ∈ ghPlusI ↔ intercellNeighbor 2 p ∉ ghPlusI then c
      else if ((2 : Fin 6), p) ∈ ghPlusI then bPlus + δPlus else bMinus + δMinus) := by
  rcases hmn : typeICoordEquiv.symm p with ⟨m, n⟩
  have hp : p = typeICoordEquiv (m, n) := by rw [← hmn, typeICoordEquiv.apply_symm_apply]
  rw [hp]
  have hm0 : m + (n - m) = n := by ring
  have hm1 : m - 1 + (n - m) = n - 1 := by ring
  have hm2 : m + (n - m + 1) = n + 1 := by ring
  simp only [typeIHoppingA_def, typeIHoppingC_def, mem_ghPlusI_iff, intercellNeighbor_def,
    typeICoordEquiv_apply, typeICoordEquiv_symm_apply, hm0, hm1, hm2]
  constructor
  · by_cases h0 : n = 0
    · subst h0; simp
    · by_cases hn : 1 ≤ n
      · have hpos : 0 ≤ n := by omega
        simp [hn, hpos]
      · have hneg : ¬ 0 ≤ n := by omega
        simp [aI_def, hn, h0, hneg]
  · by_cases h0 : n = -1
    · subst h0; simp
    · by_cases hn : 0 ≤ n
      · have hpos1 : 0 ≤ n + 1 := by omega
        simp [hn, hpos1]
      · have hn1 : ¬ 1 ≤ n + 1 := by omega
        have hneg1 : ¬ 0 ≤ n + 1 := by omega
        have hne : n + 1 ≠ 0 := by omega
        simp [hn, hn1, hneg1, hne, cI_def, aI_def]

/-- Same geometric boundary verification for Type-II hopping coefficients `typeIIHoppingA/D`. -/
theorem typeIIHopping_matches_interface (bPlus δPlus bMinus δMinus c : ℝ) (p : ℤ × ℤ) :
    (typeIIHoppingA bPlus δPlus bMinus δMinus c p =
      if ((2 : Fin 6), p) ∈ ghPlusII ↔ intercellNeighbor 2 p ∉ ghPlusII then c
      else if ((2 : Fin 6), p) ∈ ghPlusII then bPlus + δPlus else bMinus + δMinus) ∧
    (typeIIHoppingD bPlus δPlus bMinus δMinus c p =
      if ((4 : Fin 6), p) ∈ ghPlusII ↔ intercellNeighbor 4 p ∉ ghPlusII then c
      else if ((4 : Fin 6), p) ∈ ghPlusII then bPlus + δPlus else bMinus + δMinus) := by
  rcases hmn : typeIICoordEquiv.symm p with ⟨m, n⟩
  have hp : p = typeIICoordEquiv (m, n) := by rw [← hmn, typeIICoordEquiv.apply_symm_apply]
  rw [hp]
  have hm0 : m + n - m = n := by ring
  have hm1 : m + n + 1 - m = n + 1 := by ring
  have hm2 : m + n + 1 - (m - 1) = n + 2 := by ring
  simp only [typeIIHoppingA_def, typeIIHoppingD_def, mem_ghPlusII_iff, intercellNeighbor_def,
    typeIICoordEquiv_apply, typeIICoordEquiv_symm_apply, hm0, hm1, hm2]
  constructor
  · by_cases h0 : n = -1
    · subst h0; simp
    · by_cases hn : 0 ≤ n
      · have hpos1 : 0 ≤ n + 1 := by omega
        simp [hn, hpos1]
      · have hneg1 : ¬ 0 ≤ n + 1 := by omega
        simp [aII_def, hn, h0, hneg1]
  · by_cases h0 : n = -1 ∨ n = -2
    · rcases h0 with rfl | rfl <;> simp
    · have h1 : n ≠ -1 := fun h ↦ h0 (Or.inl h)
      have h2 : n ≠ -2 := fun h ↦ h0 (Or.inr h)
      by_cases hn : 0 ≤ n
      · have hpos2 : 0 ≤ n + 2 := by omega
        simp [hn, hpos2]
      · have hneg2 : ¬ 0 ≤ n + 2 := by omega
        simp [dII_def, hn, h1, h2, hneg2]

end Papers.arxiv_2504_09565

end
