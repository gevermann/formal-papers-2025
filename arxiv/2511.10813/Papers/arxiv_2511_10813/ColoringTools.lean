module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katherine Eng, Timothy Harris, Mike Krebs,
   Mason Meeks, Claudia Maria Schmidt, "Four plane unit vectors generate a $3$-colorable graph",
   arXiv:2511.10813, https://arxiv.org/abs/2511.10813. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_10813.SACGPrelims

import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# SACG Homomorphisms, Tomato Cage Theorem, and Coloring Tools

Formalization of Proposition 2.4 (Tomato Cage Theorem), Propositions 4.1–4.3, Example 4.4, and
modular / rational-interval coloring bridges for `arXiv:2511.10813` (*Four plane unit vectors
generate a $3$-colorable graph*).

## Main declarations

* `hasLoops_iff_stdBasis_mem`: loop characterization via standard basis membership in the
  $\mathbb{Z}$-column span (`Prop 4.2`).
* `sacgGraph_rowSum_hom`, `sacgGraph_rowCollapse_hom`, `sacgGraph_collapse12_hom`,
  `sacgGraph_collapse23_hom`, `sacgGraph_collapse34_hom`: row-collapse graph homomorphisms
  (`Prop 4.1`, requiring no loops in the target matrix for `SimpleGraph` irreflexivity).
* `two_le_chromaticNumber_of_not_hasLoops`, `isBipartite_iff_even_colSum`,
  `chromaticNumber_eq_two_iff_even_colSum`: bipartiteness criterion (`Prop 4.3`).
* `tomato_cage_loops`, `tomato_cage_even`, `tomato_cage_odd`: Tomato Cage Theorem (`Prop 2.4`).
* `example_9_21_1_4_chromaticNumber`: $\chi(\mathrm{SACG}(\begin{smallmatrix} 9 & 21 \\ 1 & 4
  \end{smallmatrix})) = 3$ (`Example 4.4`).
* `colorable_three_of_zmod_hom`, `colorable_three_of_rational_interval`,
  `colorable_three_of_mod_interval`, `zmod_one_two_colorable_four`: $3$- and $4$-coloring
  tools used throughout Sections 4–6.

## Source correspondence

* Section 2, Proposition 2.4: `tomato_cage_loops`, `tomato_cage_even`,
  `tomato_cage_odd`.
* Section 4, Proposition 4.1: `sacgGraph_rowCollapse_hom`,
  `sacgGraph_collapse12_hom`, `sacgGraph_collapse23_hom`, `sacgGraph_collapse34_hom`.
* Section 4, Proposition 4.2: `hasLoops_iff_stdBasis_mem`.
* Section 4, Proposition 4.3: `isBipartite_iff_even_colSum`.
* Section 4, Example 4.4: `example_9_21_1_4_chromaticNumber`.

## Formalization Notes

None (standing tacit hypotheses $m \ge 1$ in the even case of Proposition 2.4 and no loops in the
target matrix of Proposition 4.1 are explicit).
-/

public section

namespace Papers.arxiv_2511_10813

open Matrix SimpleGraph

/-! ### Row-Sum Homomorphisms, Loops, and Bipartiteness (Propositions 4.1, 4.2, 4.3) -/

/-- The graph $M^{\mathrm{SACG}}$ has a loop iff some standard basis vector $e_j$ lies in the
$\mathbb{Z}$-span of the columns of $M$. -/
theorem hasLoops_iff_stdBasis_mem {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ) :
    HasLoops M ↔
      ∃ j : Fin m, Pi.single j (1 : ℤ) ∈ Submodule.span ℤ (Set.range fun col ↦ Mᵀ col) := by
  simp only [hasLoops_iff]
  constructor
  · rintro ⟨j, u, hu⟩
    refine ⟨j, ?_⟩
    have hsum : (∑ c : Fin r, u c • Mᵀ c) = Pi.single j 1 := by
      ext i
      simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun hu i
    rw [← hsum]
    exact Submodule.sum_mem _ fun c _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, rfl⟩)
  · rintro ⟨j, hj⟩
    rw [Submodule.mem_span_range_iff_exists_fun] at hj
    rcases hj with ⟨u, hu⟩
    refine ⟨j, u, ?_⟩
    ext i
    simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun hu i

/-- Any map `f : Fin m₁ → Fin m₂` summing rows in each fiber induces a graph homomorphism
`sacgGraph M →g sacgGraph M'` whenever `M'` has no loops. -/
def sacgGraph_rowSum_hom {m₁ m₂ r : ℕ} (f : Fin m₁ → Fin m₂)
    (M : Matrix (Fin m₁) (Fin r) ℤ)
    (hnoloop : ¬ HasLoops (Matrix.of fun j c ↦ ∑ i : Fin m₁ with f i = j, M i c)) :
    sacgGraph M →g sacgGraph (Matrix.of fun j c ↦ ∑ i : Fin m₁ with f i = j, M i c) :=
  let M' : Matrix (Fin m₂) (Fin r) ℤ := Matrix.of fun j c ↦ ∑ i : Fin m₁ with f i = j, M i c
  let sumHom : (Fin m₁ → ℤ) →+ (Fin m₂ → ℤ) :=
    { toFun := fun v j ↦ ∑ i : Fin m₁ with f i = j, v i
      map_zero' := by ext j; simp
      map_add' := fun u v ↦ by ext j; simp [Finset.sum_add_distrib] }
  have hmapH : ∀ v ∈ heubergerSubgroup M, sumHom v ∈ heubergerSubgroup M' := by
    rintro _ ⟨u, rfl⟩
    refine ⟨u, ?_⟩
    ext j
    change (M' *ᵥ u) j = sumHom (M *ᵥ u) j
    simp only [sumHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Matrix.mulVec, dotProduct, M',
      Matrix.of_apply]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
  let φ : sacgGroup M →+ sacgGroup M' :=
    QuotientAddGroup.map (heubergerSubgroup M) (heubergerSubgroup M') sumHom hmapH
  { toFun := φ
    map_rel' := by
      intro x y hadj
      rw [sacgGraph_adj_iff] at hadj ⊢
      rcases hadj with ⟨_, i₀, hi₀ | hi₀⟩
      · have hstep : -φ x + φ y = sacgMk M' (Pi.single (f i₀) 1) := by
          rw [← map_neg, ← map_add, hi₀]
          change sacgMk M' (sumHom (Pi.single i₀ 1)) = _
          congr 1
          ext j
          simp only [sumHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.single_apply,
            Finset.sum_filter]
          by_cases hj : j = f i₀
          · subst hj; rw [Finset.sum_eq_single i₀] <;> simp_all
          · have hneq : f i₀ ≠ j := fun h ↦ hj h.symm
            simp only [hj, ↓reduceIte]
            exact Finset.sum_eq_zero fun i _ ↦ by
              by_cases hii : i = i₀
              · subst hii; simp [hneq]
              · simp [hii]
        refine ⟨fun heq ↦ hnoloop ⟨f i₀, ?_⟩, f i₀, Or.inl hstep⟩
        have h0 : -φ x + φ y = 0 := by rw [heq, neg_add_cancel]
        rw [hstep] at h0
        exact (QuotientAddGroup.eq_zero_iff _).mp h0
      · have hstep : -φ x + φ y = sacgMk M' (-Pi.single (f i₀) 1) := by
          rw [← map_neg, ← map_add, hi₀]
          change sacgMk M' (sumHom (-Pi.single i₀ 1)) = _
          congr 1
          ext j
          simp only [sumHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.neg_apply, Pi.single_apply,
            Finset.sum_filter]
          by_cases hj : j = f i₀
          · subst hj; rw [Finset.sum_eq_single i₀] <;> simp_all
          · have hneq : f i₀ ≠ j := fun h ↦ hj h.symm
            simp only [hj, ↓reduceIte, neg_zero]
            exact Finset.sum_eq_zero fun i _ ↦ by
              by_cases hii : i = i₀
              · subst hii; simp [hneq]
              · simp [hii]
        refine ⟨fun heq ↦ hnoloop ⟨f i₀, ?_⟩, f i₀, Or.inr hstep⟩
        have h0 : -φ x + φ y = 0 := by rw [heq, neg_add_cancel]
        rw [hstep] at h0
        have hmem : -Pi.single (f i₀) (1 : ℤ) ∈ heubergerSubgroup M' :=
          (QuotientAddGroup.eq_zero_iff _).mp h0
        simpa using (heubergerSubgroup M').neg_mem hmem }

/-- Row-index collapse map merging `i₁` and `i₂` (`i₁ ≠ i₂`) from `Fin (m + 1)` into `Fin m`. -/
def collapseRowIdx {m : ℕ} (i₁ i₂ : Fin (m + 1)) (hne : i₁ ≠ i₂) (i : Fin (m + 1)) : Fin m :=
  let target : Fin m :=
    if hlt : i₁.1 < i₂.1 then ⟨i₁.1, by have := i₂.isLt; omega⟩
    else ⟨i₁.1 - 1, by have := Fin.val_ne_of_ne hne; have := i₁.isLt; omega⟩
  if hi : i = i₂ then target
  else if hlt : i.1 < i₂.1 then ⟨i.1, by have := i₂.isLt; omega⟩
  else ⟨i.1 - 1, by have := Fin.val_ne_of_ne hi; have := i.isLt; omega⟩

/-- Collapsing any two distinct rows of $M$ by adding them induces a graph homomorphism into the
collapsed SACG when the target has no loops. -/
def sacgGraph_rowCollapse_hom {m r : ℕ} (M : Matrix (Fin (m + 1)) (Fin r) ℤ)
    (i₁ i₂ : Fin (m + 1)) (hne : i₁ ≠ i₂)
    (hnoloop : ¬ HasLoops
      (Matrix.of fun (j : Fin m) c ↦
        ∑ i : Fin (m + 1) with collapseRowIdx i₁ i₂ hne i = j, M i c)) :
    sacgGraph M →g
      sacgGraph (Matrix.of fun (j : Fin m) c ↦
        ∑ i : Fin (m + 1) with collapseRowIdx i₁ i₂ hne i = j, M i c) :=
  sacgGraph_rowSum_hom (collapseRowIdx i₁ i₂ hne) M hnoloop

/-- Collapsing rows $1$ and $2$ via $A_{1,2}$ (`collapseMatrix12`) induces a graph homomorphism
when $A_{1,2} M$ has no loops. -/
def sacgGraph_collapse12_hom (M : Matrix (Fin 4) (Fin 2) ℤ)
    (hnoloop : ¬ HasLoops (collapseMatrix12 * M)) :
    sacgGraph M →g sacgGraph (collapseMatrix12 * M) := by
  have heq : (Matrix.of fun (j : Fin 3) c ↦
      ∑ i : Fin 4 with (![0, 0, 1, 2] : Fin 4 → Fin 3) i = j, M i c) = collapseMatrix12 * M := by
    ext j c
    fin_cases j <;> simp [Finset.sum_filter, Fin.sum_univ_four]
  have hnoloop' : ¬ HasLoops (Matrix.of fun (j : Fin 3) c ↦
      ∑ i : Fin 4 with (![0, 0, 1, 2] : Fin 4 → Fin 3) i = j, M i c) := by
    rwa [heq]
  exact (sacgGraphIsoOfSubgroupEq (by rw [heq])).toHom.comp
    (sacgGraph_rowSum_hom (![0, 0, 1, 2] : Fin 4 → Fin 3) M hnoloop')

/-- Collapsing rows $2$ and $3$ via $A_{2,3}$ (`collapseMatrix23`) induces a graph homomorphism
when $A_{2,3} M$ has no loops. -/
def sacgGraph_collapse23_hom (M : Matrix (Fin 4) (Fin 2) ℤ)
    (hnoloop : ¬ HasLoops (collapseMatrix23 * M)) :
    sacgGraph M →g sacgGraph (collapseMatrix23 * M) := by
  have heq : (Matrix.of fun (j : Fin 3) c ↦
      ∑ i : Fin 4 with (![0, 1, 1, 2] : Fin 4 → Fin 3) i = j, M i c) = collapseMatrix23 * M := by
    ext j c
    fin_cases j <;> simp [Finset.sum_filter, Fin.sum_univ_four]
  have hnoloop' : ¬ HasLoops (Matrix.of fun (j : Fin 3) c ↦
      ∑ i : Fin 4 with (![0, 1, 1, 2] : Fin 4 → Fin 3) i = j, M i c) := by
    rwa [heq]
  exact (sacgGraphIsoOfSubgroupEq (by rw [heq])).toHom.comp
    (sacgGraph_rowSum_hom (![0, 1, 1, 2] : Fin 4 → Fin 3) M hnoloop')

/-- Collapsing rows $3$ and $4$ via $A_{3,4}$ (`collapseMatrix34`) induces a graph homomorphism
when $A_{3,4} M$ has no loops. -/
def sacgGraph_collapse34_hom (M : Matrix (Fin 4) (Fin 2) ℤ)
    (hnoloop : ¬ HasLoops (collapseMatrix34 * M)) :
    sacgGraph M →g sacgGraph (collapseMatrix34 * M) := by
  have heq : (Matrix.of fun (j : Fin 3) c ↦
      ∑ i : Fin 4 with (![0, 1, 2, 2] : Fin 4 → Fin 3) i = j, M i c) = collapseMatrix34 * M := by
    ext j c
    fin_cases j <;> simp [Finset.sum_filter, Fin.sum_univ_four]
  have hnoloop' : ¬ HasLoops (Matrix.of fun (j : Fin 3) c ↦
      ∑ i : Fin 4 with (![0, 1, 2, 2] : Fin 4 → Fin 3) i = j, M i c) := by
    rwa [heq]
  exact (sacgGraphIsoOfSubgroupEq (by rw [heq])).toHom.comp
    (sacgGraph_rowSum_hom (![0, 1, 2, 2] : Fin 4 → Fin 3) M hnoloop')

/-- Every loopless SACG with $m \ge 1$ rows has at least one edge and hence $\chi \ge 2$. -/
theorem two_le_chromaticNumber_of_not_hasLoops {m r : ℕ} (hm : 0 < m)
    (M : Matrix (Fin m) (Fin r) ℤ) (hnoloop : ¬ HasLoops M) :
    2 ≤ (sacgGraph M).chromaticNumber := by
  let i₀ : Fin m := ⟨0, hm⟩
  refine SimpleGraph.two_le_chromaticNumber_of_adj (u := 0) (v := sacgMk M (Pi.single i₀ 1)) ?_
  rw [sacgGraph_adj_iff]
  refine ⟨?_, i₀, Or.inl (by simp)⟩
  intro heq
  apply hnoloop
  exact ⟨i₀, (QuotientAddGroup.eq_zero_iff _).mp (by simpa using heq.symm)⟩

/-- A loopless SACG is bipartite iff every column sum of its Heuberger matrix is even. -/
theorem isBipartite_iff_even_colSum {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ)
    (hnoloop : ¬ HasLoops M) :
    (sacgGraph M).IsBipartite ↔ ∀ j : Fin r, Even (∑ i : Fin m, M i j) := by
  rw [← SimpleGraph.chromaticNumber_le_two_iff_isBipartite,
    show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) by norm_num, SimpleGraph.chromaticNumber_le_iff_colorable]
  constructor
  · rintro ⟨κ⟩ j
    have hstep : ∀ (x : sacgGroup M) (i : Fin m),
        κ (x + sacgMk M (Pi.single i 1)) = 1 - κ x := by
      intro x i
      have hadj : (sacgGraph M).Adj x (x + sacgMk M (Pi.single i 1)) := by
        rw [sacgGraph_adj_iff]
        refine ⟨?_, i, Or.inl (by abel)⟩
        intro heq
        apply hnoloop
        refine ⟨i, (QuotientAddGroup.eq_zero_iff _).mp ?_⟩
        have h0 := congrArg (· - x) heq.symm
        simpa using h0
      have hne := κ.valid hadj
      omega
    have hneg : ∀ (x : sacgGroup M) (i : Fin m),
        κ (x - sacgMk M (Pi.single i 1)) = 1 - κ x := by
      intro x i
      have h1 := hstep (x - sacgMk M (Pi.single i 1)) i
      have hsub : x - sacgMk M (Pi.single i 1) + sacgMk M (Pi.single i 1) = x := by abel
      rw [hsub] at h1
      omega
    have hshift : ∀ (x : sacgGroup M) (a : ℤ) (i : Fin m),
        (κ (x + sacgMk M (a • Pi.single i 1)) : ℤ) ≡ (κ x : ℤ) + a [ZMOD 2] := by
      intro x a i
      induction a using Int.induction_on with
      | zero => simp
      | succ n ih =>
        have hadd : x + sacgMk M (((n : ℤ) + 1) • Pi.single i 1) =
            (x + sacgMk M ((n : ℤ) • Pi.single i 1)) + sacgMk M (Pi.single i 1) := by
          rw [add_smul, one_smul, map_add, add_assoc]
        rw [hadd, hstep]
        have hcast : ((1 - κ (x + sacgMk M ((n : ℤ) • Pi.single i 1)) : Fin 2) : ℤ) =
            (1 : ℤ) - (κ (x + sacgMk M ((n : ℤ) • Pi.single i 1)) : ℤ) := by
          generalize κ (x + sacgMk M ((n : ℤ) • Pi.single i 1)) = c
          fin_cases c <;> norm_num
        rw [hcast]
        have ih1 : ((1 : ℤ) - (κ (x + sacgMk M ((n : ℤ) • Pi.single i 1)) : ℤ)) ≡
            (1 : ℤ) - ((κ x : ℤ) + n) [ZMOD 2] := Int.ModEq.sub_left 1 ih
        refine ih1.trans ?_
        rw [Int.ModEq, Int.emod_eq_emod_iff_emod_sub_eq_zero]
        ring_nf; omega
      | pred n ih =>
        have hsub : x + sacgMk M ((-(n : ℤ) - 1) • Pi.single i 1) =
            (x + sacgMk M ((-(n : ℤ)) • Pi.single i 1)) - sacgMk M (Pi.single i 1) := by
          rw [sub_smul, one_smul, map_sub, add_sub_assoc]
        rw [hsub, hneg]
        have hcast : ((1 - κ (x + sacgMk M ((-(n : ℤ)) • Pi.single i 1)) : Fin 2) : ℤ) =
            (1 : ℤ) - (κ (x + sacgMk M ((-(n : ℤ)) • Pi.single i 1)) : ℤ) := by
          generalize κ (x + sacgMk M ((-(n : ℤ)) • Pi.single i 1)) = c
          fin_cases c <;> norm_num
        rw [hcast]
        have ih1 : ((1 : ℤ) - (κ (x + sacgMk M ((-(n : ℤ)) • Pi.single i 1)) : ℤ)) ≡
            (1 : ℤ) - ((κ x : ℤ) - n) [ZMOD 2] := Int.ModEq.sub_left 1 ih
        refine ih1.trans ?_
        rw [Int.ModEq, Int.emod_eq_emod_iff_emod_sub_eq_zero]
        ring_nf; omega
    have hvec : ∀ (v : Fin m → ℤ),
        (κ (sacgMk M v) : ℤ) ≡ (κ 0 : ℤ) + ∑ i : Fin m, v i [ZMOD 2] := by
      intro v
      have hdecomp : v = ∑ i : Fin m, v i • Pi.single i 1 := by
        ext k
        rw [Finset.sum_apply, Finset.sum_eq_single k]
        · simp
        · intro b _ hb; simp [hb.symm]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
      clear hnoloop
      have hgen : ∀ (s : Finset (Fin m)),
          (κ (sacgMk M (∑ i ∈ s, v i • Pi.single i 1)) : ℤ) ≡
            (κ 0 : ℤ) + ∑ i ∈ s, v i [ZMOD 2] := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert i s his ih =>
          rw [Finset.sum_insert his, map_add, add_comm (sacgMk M (v i • Pi.single i 1)),
            Finset.sum_insert his]
          have hs := hshift (sacgMk M (∑ k ∈ s, v k • Pi.single k 1)) (v i) i
          refine hs.trans ?_
          rw [add_comm (v i), ← add_assoc]
          exact ih.add_right (v i)
      have htot := hgen Finset.univ
      rwa [← hdecomp] at htot
    have hcolH : M *ᵥ Pi.single j 1 ∈ heubergerSubgroup M := ⟨Pi.single j 1, rfl⟩
    have hmk0 : sacgMk M (M *ᵥ Pi.single j 1) = 0 := (QuotientAddGroup.eq_zero_iff _).mpr hcolH
    have hmod := hvec (M *ᵥ Pi.single j 1)
    rw [hmk0] at hmod
    have hsum : (∑ i : Fin m, (M *ᵥ Pi.single j 1) i) = ∑ i : Fin m, M i j := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hb; simp [hb]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    rw [hsum] at hmod
    have h2dvd : (2 : ℤ) ∣ ∑ i : Fin m, M i j := by
      have hdiff : ((κ 0 : ℤ) - ((κ 0 : ℤ) + ∑ i : Fin m, M i j)) = -(∑ i : Fin m, M i j) := by
        ring
      rw [Int.ModEq, Int.emod_eq_emod_iff_emod_sub_eq_zero, hdiff] at hmod
      exact Int.dvd_neg.mp (Int.dvd_of_emod_eq_zero hmod)
    exact even_iff_two_dvd.mpr h2dvd
  · intro heven
    let parityHom : (Fin m → ℤ) →+ ZMod 2 :=
      { toFun := fun v ↦ ∑ i : Fin m, (v i : ZMod 2)
        map_zero' := by simp
        map_add' := fun u v ↦ by simp [Finset.sum_add_distrib] }
    have hker : heubergerSubgroup M ≤ parityHom.ker := by
      rintro _ ⟨u, rfl⟩
      rw [AddMonoidHom.mem_ker]
      change parityHom (M *ᵥ u) = 0
      simp only [parityHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Matrix.mulVec, dotProduct,
        Int.cast_sum, Int.cast_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [← Finset.sum_mul]
      obtain ⟨k, hk⟩ := heven j
      have hz : (∑ i : Fin m, (M i j : ZMod 2)) = 0 := by
        have h2k : (∑ i : Fin m, M i j : ℤ) = 2 * k := by linarith
        have hcast : ((∑ i : Fin m, M i j : ℤ) : ZMod 2) = 0 := by
          rw [h2k, Int.cast_mul, show ((2 : ℤ) : ZMod 2) = 0 by decide, zero_mul]
        simpa only [Int.cast_sum] using hcast
      rw [hz, zero_mul]
    let c := QuotientAddGroup.lift (heubergerSubgroup M) parityHom hker
    refine ⟨SimpleGraph.Coloring.mk (fun x ↦ ⟨(c x).val, ZMod.val_lt (c x)⟩) ?_⟩
    intro x y hadj hcol
    rw [sacgGraph_adj_iff] at hadj
    rcases hadj with ⟨_, i, hi | hi⟩
    · have hdiff : c y - c x = 1 := by
        rw [← map_sub, sub_eq_neg_add, hi]
        change parityHom (Pi.single i 1) = 1
        simp [parityHom, Pi.single_apply]
      have hcxy : c x = c y := ZMod.val_injective 2 (congrArg Fin.val hcol)
      rw [hcxy, sub_self] at hdiff
      exact one_ne_zero hdiff.symm
    · have hdiff : c y - c x = -1 := by
        rw [← map_sub, sub_eq_neg_add, hi]
        change parityHom (-Pi.single i 1) = -1
        simp [parityHom, Pi.single_apply]
      have hcxy : c x = c y := ZMod.val_injective 2 (congrArg Fin.val hcol)
      rw [hcxy, sub_self] at hdiff
      exact absurd hdiff (by decide)

theorem chromaticNumber_eq_two_iff_even_colSum {m r : ℕ} (hm : 0 < m)
    (M : Matrix (Fin m) (Fin r) ℤ) (hnoloop : ¬ HasLoops M) :
    (sacgGraph M).chromaticNumber = 2 ↔ ∀ j : Fin r, Even (∑ i : Fin m, M i j) := by
  have h2 := two_le_chromaticNumber_of_not_hasLoops hm M hnoloop
  rw [← isBipartite_iff_even_colSum M hnoloop, ← SimpleGraph.chromaticNumber_le_two_iff_isBipartite]
  exact ⟨fun h ↦ le_of_eq h, fun h ↦ le_antisymm h h2⟩

/-! ### Modular and Interval Coloring Bridge Lemmas -/

/-- A homomorphism into $\mathbb{Z}/3\mathbb{Z}$ sending every standard basis vector $e_i$ to a
nonzero residue $u_i \in \{1, 2\} \subset \mathbb{Z}/3\mathbb{Z}$ gives a proper $3$-coloring of
$M^{\mathrm{SACG}}$. -/
theorem colorable_three_of_zmod_hom {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ)
    (u : Fin m → ZMod 3) (hu : ∀ i : Fin m, u i ≠ 0)
    (horth : ∀ j : Fin r, ∑ i : Fin m, (M i j : ZMod 3) * u i = 0) :
    (sacgGraph M).Colorable 3 := by
  let f : (Fin m → ℤ) →+ ZMod 3 :=
    { toFun := fun v ↦ ∑ i : Fin m, (v i : ZMod 3) * u i
      map_zero' := by simp
      map_add' := fun a b ↦ by simp [add_mul, Finset.sum_add_distrib] }
  have hker : heubergerSubgroup M ≤ f.ker := by
    rintro _ ⟨w, rfl⟩
    rw [AddMonoidHom.mem_ker]
    change f (M *ᵥ w) = 0
    simp only [f, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Matrix.mulVec, dotProduct, Int.cast_sum,
      Int.cast_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hfac : (∑ i : Fin m, (M i j : ZMod 3) * (w j : ZMod 3) * u i) =
        (w j : ZMod 3) * ∑ i : Fin m, (M i j : ZMod 3) * u i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hfac, horth j, mul_zero]
  let c := QuotientAddGroup.lift (heubergerSubgroup M) f hker
  refine ⟨SimpleGraph.Coloring.mk (fun x ↦ ⟨(c x).val, ZMod.val_lt (c x)⟩) ?_⟩
  intro x y hadj hcol
  rw [sacgGraph_adj_iff] at hadj
  rcases hadj with ⟨_, i, hi | hi⟩
  · have hdiff : c y - c x = u i := by
      rw [← map_sub, sub_eq_neg_add, hi]
      change f (Pi.single i 1) = u i
      simp [f, Pi.single_apply]
    have hxy : c x = c y := ZMod.val_injective 3 (congrArg Fin.val hcol)
    rw [hxy, sub_self] at hdiff
    exact hu i hdiff.symm
  · have hdiff : c y - c x = -u i := by
      rw [← map_sub, sub_eq_neg_add, hi]
      change f (-Pi.single i 1) = -u i
      simp [f, Pi.single_apply]
    have hxy : c x = c y := ZMod.val_injective 3 (congrArg Fin.val hcol)
    rw [hxy, sub_self] at hdiff
    exact hu i (neg_eq_zero.mp hdiff.symm)

/-- Rational interval $3$-coloring bridge: if weights $\alpha_i \in [1/3, 2/3] \cap \mathbb{Q}$ make
every column dot product an integer, then $M^{\mathrm{SACG}}$ is $3$-colorable. -/
theorem colorable_three_of_rational_interval {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ)
    (α : Fin m → ℚ) (hα : ∀ i : Fin m, (1 : ℚ) / 3 ≤ α i ∧ α i ≤ 2 / 3)
    (hint : ∀ j : Fin r, ∃ z : ℤ, ∑ i : Fin m, (M i j : ℚ) * α i = z) :
    (sacgGraph M).Colorable 3 := by
  choose z hz using hint
  let s : (Fin m → ℤ) →+ ℚ :=
    { toFun := fun v ↦ ∑ i : Fin m, (v i : ℚ) * α i
      map_zero' := by simp
      map_add' := fun a b ↦ by simp [add_mul, Finset.sum_add_distrib] }
  have hcol_well : ∀ x y : Fin m → ℤ, -x + y ∈ heubergerSubgroup M →
      Int.floor (3 * s x) % 3 = Int.floor (3 * s y) % 3 := by
    intro x y ⟨w, hw⟩
    change M *ᵥ w = -x + y at hw
    have hxy : y = x + M *ᵥ w := by
      ext i
      have h1 := congrFun hw i
      simp only [Pi.add_apply, Pi.neg_apply] at h1 ⊢
      linarith
    have hs : s y = s x + ∑ j : Fin r, (w j : ℚ) * (z j : ℚ) := by
      rw [hxy, map_add]
      congr 1
      simp only [s, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Matrix.mulVec, dotProduct, Int.cast_sum,
        Int.cast_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hfac : (∑ i : Fin m, (M i j : ℚ) * (w j : ℚ) * α i) =
          (w j : ℚ) * ∑ i : Fin m, (M i j : ℚ) * α i := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hfac, hz j]
    let K : ℤ := ∑ j : Fin r, w j * z j
    have h3s : 3 * s y = 3 * s x + ((3 * K : ℤ) : ℚ) := by
      rw [hs]; push_cast [K]; ring
    rw [h3s, Int.floor_add_intCast]
    omega
  let colMap : (Fin m → ℤ) → Fin 3 := fun v ↦
    ⟨(Int.floor (3 * s v) % 3).toNat, by
      have h0 : 0 ≤ Int.floor (3 * s v) % (3 : ℤ) :=
        Int.emod_nonneg _ (by norm_num : (3 : ℤ) ≠ 0)
      have h3 : Int.floor (3 * s v) % (3 : ℤ) < 3 :=
        Int.emod_lt_of_pos _ (by norm_num : (0 : ℤ) < 3)
      omega⟩
  let colorLift : sacgGroup M → Fin 3 := Quotient.lift colMap (fun x y hrel ↦ by
    have hrel' : -x + y ∈ heubergerSubgroup M := (QuotientAddGroup.leftRel_apply).mp hrel
    have hmod := hcol_well x y hrel'
    ext; exact congrArg Int.toNat hmod)
  have hstep : ∀ (x y : sacgGroup M) (i : Fin m),
      -x + y = sacgMk M (Pi.single i 1) → colorLift x ≠ colorLift y := by
    intro x y i hi hcol
    obtain ⟨vx, rfl⟩ := QuotientAddGroup.mk'_surjective (heubergerSubgroup M) x
    obtain ⟨vy, rfl⟩ := QuotientAddGroup.mk'_surjective (heubergerSubgroup M) y
    have hmem : -(vx + Pi.single i 1) + vy ∈ heubergerSubgroup M := by
      have h1 : sacgMk M (-vx + vy) = sacgMk M (Pi.single i 1) := by
        simpa [map_add, map_neg] using hi
      have h0 : sacgMk M (-(vx + Pi.single i 1) + vy) = 0 := by
        have hsum : -(vx + Pi.single i 1) + vy = (-vx + vy) - Pi.single i 1 := by abel
        rw [hsum, map_sub, h1, sub_self]
      exact (QuotientAddGroup.eq_zero_iff _).mp h0
    have hmod := hcol_well (vx + Pi.single i 1) vy hmem
    have hs1 : s (vx + Pi.single i 1) = s vx + α i := by
      rw [map_add]; congr 1; simp [s, Pi.single_apply]
    have hlo : (1 : ℚ) ≤ 3 * α i := by linarith [(hα i).1]
    have hhi : 3 * α i ≤ 2 := by linarith [(hα i).2]
    have hfl_lo : Int.floor (3 * s vx) + 1 ≤ Int.floor (3 * s (vx + Pi.single i 1)) := by
      rw [hs1, mul_add]
      have : ((Int.floor (3 * s vx) + 1 : ℤ) : ℚ) ≤ 3 * s vx + 3 * α i := by
        push_cast; have hfl := Int.floor_le (3 * s vx); linarith
      exact Int.le_floor.mpr this
    have hfl_hi : Int.floor (3 * s (vx + Pi.single i 1)) ≤ Int.floor (3 * s vx) + 2 := by
      rw [hs1, mul_add]
      have : 3 * s vx + 3 * α i < ((Int.floor (3 * s vx) + 3 : ℤ) : ℚ) := by
        push_cast; have hlt := Int.lt_floor_add_one (3 * s vx); linarith
      have hlt' : Int.floor (3 * s vx + 3 * α i) < Int.floor (3 * s vx) + 3 :=
        Int.floor_lt.mpr this
      omega
    have hval : (colorLift (sacgMk M vx)).val = (colorLift (sacgMk M vy)).val :=
      congrArg Fin.val hcol
    change (Quotient.lift colMap _ (QuotientAddGroup.mk vx)).val =
      (Quotient.lift colMap _ (QuotientAddGroup.mk vy)).val at hval
    rw [Quotient.lift_mk, Quotient.lift_mk] at hval
    dsimp [colMap] at hval
    have hx0 : 0 ≤ Int.floor (3 * s vx) % (3 : ℤ) :=
      Int.emod_nonneg _ (by norm_num : (3 : ℤ) ≠ 0)
    have hx3 : Int.floor (3 * s vx) % (3 : ℤ) < 3 :=
      Int.emod_lt_of_pos _ (by norm_num : (0 : ℤ) < 3)
    have hy0 : 0 ≤ Int.floor (3 * s vy) % (3 : ℤ) :=
      Int.emod_nonneg _ (by norm_num : (3 : ℤ) ≠ 0)
    have hy3 : Int.floor (3 * s vy) % (3 : ℤ) < 3 :=
      Int.emod_lt_of_pos _ (by norm_num : (0 : ℤ) < 3)
    omega
  refine ⟨SimpleGraph.Coloring.mk colorLift ?_⟩
  intro x y hadj
  rw [sacgGraph_adj_iff] at hadj
  rcases hadj with ⟨_, i, hi | hi⟩
  · exact hstep x y i hi
  · refine Ne.symm (hstep y x i ?_)
    have h1 : -y + x = -(-x + y) := by abel
    rw [h1, hi, ← map_neg, neg_neg]

/-- Modular $3K$-interval $3$-coloring bridge: if weights $w_i \in \mathbb{Z}/(3K)\mathbb{Z}$
satisfy $K \le w_i.\mathrm{val} \le 2K$ ($K > 0$) and make every column dot product $0$ mod $3K$,
then $M^{\mathrm{SACG}}$ is $3$-colorable. -/
theorem colorable_three_of_mod_interval {m r K : ℕ} (hK : 0 < K) (M : Matrix (Fin m) (Fin r) ℤ)
    (w : Fin m → ZMod (3 * K)) (hw : ∀ i : Fin m, K ≤ (w i).val ∧ (w i).val ≤ 2 * K)
    (horth : ∀ j : Fin r, ∑ i : Fin m, (M i j : ZMod (3 * K)) * w i = 0) :
    (sacgGraph M).Colorable 3 := by
  have : NeZero (3 * K) := ⟨by omega⟩
  let α : Fin m → ℚ := fun i ↦ ((w i).val : ℚ) / (3 * (K : ℚ))
  have hKpos : (0 : ℚ) < K := Nat.cast_pos.mpr hK
  refine colorable_three_of_rational_interval M α (fun i ↦ ?_) (fun j ↦ ?_)
  · rcases hw i with ⟨hlo, hhi⟩
    have hloQ : (K : ℚ) ≤ (w i).val := by exact_mod_cast hlo
    have hhiQ : ((w i).val : ℚ) ≤ 2 * K := by exact_mod_cast hhi
    constructor
    · rw [le_div_iff₀ (by positivity)]; linarith
    · rw [div_le_iff₀ (by positivity)]; linarith
  · have hz := horth j
    have hdvd : ((3 * K : ℕ) : ℤ) ∣ ∑ i : Fin m, M i j * ((w i).val : ℤ) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have hcast : ((∑ i : Fin m, M i j * ((w i).val : ℤ) : ℤ) : ZMod (3 * K)) = 0 := by
        simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
        exact hz
      exact hcast
    rcases hdvd with ⟨z, hz'⟩
    refine ⟨z, ?_⟩
    have hsumQ : (∑ i : Fin m, (M i j : ℚ) * ((w i).val : ℚ)) = (3 * (K : ℚ)) * (z : ℚ) := by
      exact_mod_cast hz'
    calc
      ∑ i : Fin m, (M i j : ℚ) * (((w i).val : ℚ) / (3 * (K : ℚ)))
          = (∑ i : Fin m, (M i j : ℚ) * ((w i).val : ℚ)) / (3 * (K : ℚ)) := by
            rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ((3 * (K : ℚ)) * (z : ℚ)) / (3 * (K : ℚ)) := by rw [hsumQ]
      _ = z := by field_simp

/-! ### Tomato Cage Theorem and Example -/

/-- An $m \times 1$ integer matrix $M$ has loops iff its single column is $\pm e_i$ for some $i$. -/
theorem tomato_cage_loops {m : ℕ} (M : Matrix (Fin m) (Fin 1) ℤ) :
    HasLoops M ↔
      ∃ i : Fin m, (fun k ↦ M k 0) = Pi.single i 1 ∨ (fun k ↦ M k 0) = -Pi.single i 1 := by
  rw [hasLoops_iff]
  constructor
  · rintro ⟨i, u, hu⟩
    have hmul : (u 0) • (fun k ↦ M k 0) = Pi.single i (1 : ℤ) := by
      ext k; simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun hu k
    have hi := congrFun hmul i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.single_eq_same] at hi
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hi with ⟨hu1, _⟩ | ⟨hu1, _⟩
    · refine ⟨i, Or.inl ?_⟩; simpa [hu1] using hmul
    · refine ⟨i, Or.inr ?_⟩
      ext k
      have hk := congrFun hmul k
      simp only [Pi.smul_apply, smul_eq_mul, hu1, neg_mul, one_mul] at hk
      simp [← hk]
  · rintro ⟨i, hi | hi⟩
    · refine ⟨i, fun _ ↦ 1, ?_⟩
      ext k; simpa [Matrix.mulVec, dotProduct] using congrFun hi k
    · refine ⟨i, fun _ ↦ -1, ?_⟩
      ext k; simpa [Matrix.mulVec, dotProduct] using congrArg Neg.neg (congrFun hi k)

/-- A loopless $m \times 1$ SACG ($m \ge 1$) with even column sum has chromatic number $2$. -/
theorem tomato_cage_even {m : ℕ} (hm : 0 < m) (M : Matrix (Fin m) (Fin 1) ℤ)
    (hnoloop : ¬ HasLoops M) (heven : Even (∑ i : Fin m, M i 0)) :
    (sacgGraph M).chromaticNumber = 2 := by
  rw [chromaticNumber_eq_two_iff_even_colSum hm M hnoloop]
  intro j; have hj0 : j = 0 := Subsingleton.elim j 0; subst hj0; exact heven

private theorem sacgGraph_colorable_three_of_fin1_odd {m : ℕ} (M : Matrix (Fin m) (Fin 1) ℤ)
    (hnoloop : ¬ HasLoops M) (hodd : Odd (∑ i : Fin m, M i 0)) :
    (sacgGraph M).Colorable 3 := by
  let A : ℕ := ∑ i : Fin m, (M i 0).natAbs
  have h2dvd : (2 : ℤ) ∣ (A : ℤ) - ∑ i : Fin m, M i 0 := by
    push_cast [A]
    rw [← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun i _ ↦ ?_
    rcases Int.natAbs_eq (M i 0) with h | h
    · rw [h, Int.abs_natCast]; exact ⟨0, by ring⟩
    · rw [h, abs_neg, Int.abs_natCast]; exact ⟨(M i 0).natAbs, by ring⟩
  rcases hodd with ⟨k, hk⟩
  rcases h2dvd with ⟨q, hq⟩
  have hAodd : A % 2 = 1 := by omega
  have hAne1 : A ≠ 1 := by
    intro hA1
    have hnonzero : ∃ i₀ : Fin m, M i₀ 0 ≠ 0 := by
      by_contra! hz
      have hA0 : A = 0 := Finset.sum_eq_zero fun i _ ↦ by simp [hz i]
      omega
    obtain ⟨i₀, hi₀⟩ := hnonzero
    have hi0_pos : 1 ≤ (M i₀ 0).natAbs := Int.natAbs_pos.mpr hi₀
    have hrest : ∀ i : Fin m, i ≠ i₀ → M i 0 = 0 := by
      intro i hne
      have hpair : (M i₀ 0).natAbs + (M i 0).natAbs =
          ∑ x ∈ ({i₀, i} : Finset (Fin m)), (M x 0).natAbs := by
        rw [Finset.sum_pair hne.symm]
      have hle : (M i₀ 0).natAbs + (M i 0).natAbs ≤ A :=
        hpair ▸ Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      exact Int.natAbs_eq_zero.mp (by omega)
    have hi0_abs : (M i₀ 0).natAbs = 1 := by
      have hle := Finset.single_le_sum (f := fun i ↦ (M i 0).natAbs)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀)
      omega
    apply hnoloop
    rw [tomato_cage_loops]
    refine ⟨i₀, ?_⟩
    rcases Int.natAbs_eq (M i₀ 0) with h | h
    · refine Or.inl (funext fun r ↦ ?_)
      by_cases hr : r = i₀
      · subst hr; rw [h, hi0_abs]; simp only [Pi.single_eq_same]; norm_num
      · simp [hrest r hr, Pi.single_eq_of_ne hr]
    · refine Or.inr (funext fun r ↦ ?_)
      by_cases hr : r = i₀
      · subst hr; rw [h, hi0_abs]; simp only [Pi.neg_apply, Pi.single_eq_same]; norm_num
      · simp [hrest r hr, Pi.single_eq_of_ne hr]
  have hA3 : 3 ≤ A := by omega
  let α : Fin m → ℚ := fun i ↦
    1 / 2 + (if 0 ≤ M i 0 then (1 : ℚ) else -1) / (2 * (A : ℚ))
  refine colorable_three_of_rational_interval M α (fun i ↦ ?_) (fun j ↦ ?_)
  · have hA_pos : (0 : ℚ) < A := by exact_mod_cast (by omega : 0 < A)
    have hA_ge3 : (3 : ℚ) ≤ A := by exact_mod_cast hA3
    have hinv_pos : (0 : ℚ) ≤ 1 / (2 * (A : ℚ)) := by positivity
    have hinv_le : 1 / (2 * (A : ℚ)) ≤ 1 / 6 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    dsimp [α]
    split_ifs
    · constructor <;> linarith
    · rw [neg_div]; constructor <;> linarith
  · have hj0 : j = 0 := Subsingleton.elim j 0; subst hj0
    refine ⟨k + 1, ?_⟩
    have hterm : ∀ i : Fin m, (M i 0 : ℚ) * α i =
        (M i 0 : ℚ) / 2 + ((M i 0).natAbs : ℚ) / (2 * (A : ℚ)) := by
      intro i
      dsimp [α]
      by_cases hi : 0 ≤ M i 0
      · simp only [hi, ↓reduceIte]
        have hpos : ((M i 0).natAbs : ℚ) = (M i 0 : ℚ) := by
          simpa using congrArg (Int.cast (R := ℚ)) (Int.natAbs_of_nonneg hi)
        rw [hpos]
        ring
      · simp only [hi, ↓reduceIte]
        have hneg : ((M i 0).natAbs : ℚ) = -(M i 0 : ℚ) := by
          simpa using congrArg (Int.cast (R := ℚ)) (Int.ofNat_natAbs_of_nonpos (le_of_not_ge hi))
        rw [hneg]
        ring
    have hsum : (∑ i : Fin m, (M i 0 : ℚ) * α i) =
        (∑ i : Fin m, (M i 0 : ℚ)) / 2 + (∑ i : Fin m, ((M i 0).natAbs : ℚ)) / (2 * (A : ℚ)) := by
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_div]
    rw [hsum]
    have hA_ne : (A : ℚ) ≠ 0 := by exact_mod_cast (by omega : A ≠ 0)
    have hsum_num : (∑ i : Fin m, (M i 0 : ℚ)) = (2 * (k : ℚ) + 1) := by
      exact_mod_cast hk
    have hsum_abs : (∑ i : Fin m, ((M i 0).natAbs : ℚ)) = (A : ℚ) := by
      exact_mod_cast rfl
    rw [hsum_num, hsum_abs]
    field_simp
    push_cast
    ring

/-- A loopless $m \times 1$ SACG with odd column sum has chromatic number $3$. -/
theorem tomato_cage_odd {m : ℕ} (M : Matrix (Fin m) (Fin 1) ℤ)
    (hnoloop : ¬ HasLoops M) (hodd : Odd (∑ i : Fin m, M i 0)) :
    (sacgGraph M).chromaticNumber = 3 := by
  have hle : (sacgGraph M).chromaticNumber ≤ 3 :=
    (sacgGraph_colorable_three_of_fin1_odd M hnoloop hodd).chromaticNumber_le
  have hnot2 : ¬ (sacgGraph M).IsBipartite := by
    rw [isBipartite_iff_even_colSum M hnoloop]
    intro heven
    exact (Int.not_even_iff_odd.mpr hodd) (heven 0)
  rw [← SimpleGraph.chromaticNumber_le_two_iff_isBipartite] at hnot2
  have h3 : (3 : ℕ∞) ≤ (sacgGraph M).chromaticNumber := by
    rcases le_or_gt (3 : ℕ∞) (sacgGraph M).chromaticNumber with h | h
    · exact h
    · exfalso; apply hnot2
      have hlt : (sacgGraph M).chromaticNumber < 2 + 1 := by
        simpa only [show (2 : ℕ∞) + 1 = 3 by norm_num] using h
      exact Order.le_of_lt_add_one hlt
  exact le_antisymm hle h3

/-- The $2 \times 2$ matrix with rows $(9, 21)$ and $(1, 4)$ generates an SACG with chromatic
number $3$. -/
theorem example_9_21_1_4_chromaticNumber :
    (sacgGraph (Matrix.of ![![9, 21], ![1, 4]])).chromaticNumber = 3 := by
  let M : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![9, 21], ![1, 4]]
  change (sacgGraph M).chromaticNumber = 3
  let M1 : Matrix (Fin 1) (Fin 2) ℤ := Matrix.of ![![10, 25]]
  let U1 := addColMatrix (0 : Fin 2) 1 (-2)
  let U2 := addColMatrix (1 : Fin 2) 0 (-2)
  let M2 : Matrix (Fin 1) (Fin 2) ℤ := (M1 * U1) * U2
  have hMU1 : M1 * U1 = Matrix.of ![![10, 5]] := by
    ext i j
    have hi0 : i = 0 := Subsingleton.elim i 0; subst hi0
    have hne : (0 : Fin 2) ≠ 1 := by decide
    fin_cases j
    · simp [M1, U1, mul_addColMatrix_apply _ hne]
    · simp [M1, U1, mul_addColMatrix_apply _ hne]
  have hM2 : M2 = Matrix.of ![![0, 5]] := by
    ext i j
    have hi0 : i = 0 := Subsingleton.elim i 0; subst hi0
    have hne : (1 : Fin 2) ≠ 0 := by decide
    change ((M1 * U1) * U2) 0 j = _
    rw [hMU1]
    fin_cases j <;> simp [U2, mul_addColMatrix_apply _ hne]
  have hM2_0 : ∀ i : Fin 1, M2 i 0 = 0 := fun i ↦ by
    have hi0 : i = 0 := Subsingleton.elim i 0; subst hi0; rw [hM2]; rfl
  let M3 : Matrix (Fin 1) (Fin 1) ℤ := Matrix.of fun i (j : Fin 1) ↦ M2 i ((0 : Fin 2).succAbove j)
  have hM3 : M3 = Matrix.of ![![5]] := by
    ext i j
    have hi0 : i = 0 := Subsingleton.elim i 0; subst hi0
    have hj0 : j = 0 := Subsingleton.elim j 0; subst hj0
    simp [M3, hM2]
  have hnoloop3 : ¬ HasLoops M3 := by
    rw [tomato_cage_loops]
    rintro ⟨i, hi | hi⟩ <;> (
      have hi0 : i = 0 := Subsingleton.elim i 0; subst hi0
      have h0 := congrFun hi 0
      simp [hM3] at h0)
  have hodd3 : Odd (∑ i : Fin 1, M3 i 0) := by
    rw [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hM3]
    exact ⟨2, by norm_num⟩
  have hchi3 : (sacgGraph M3).chromaticNumber = 3 := tomato_cage_odd M3 hnoloop3 hodd3
  have hchi2 : (sacgGraph M2).chromaticNumber = 3 := by
    have he := sacgGraph_deleteZeroCol_iso M2 0 hM2_0
    exact (le_antisymm (SimpleGraph.chromaticNumber_mono_of_hom he.toHom)
      (SimpleGraph.chromaticNumber_mono_of_hom he.symm.toHom)).symm.trans hchi3
  have hchi1 : (sacgGraph M1).chromaticNumber = 3 := by
    rw [← chromaticNumber_mul_unimodular M1
        (isUnimodular_addColMatrix (by decide : (0 : Fin 2) ≠ 1) (-2)),
      ← chromaticNumber_mul_unimodular (M1 * U1)
        (isUnimodular_addColMatrix (by decide : (1 : Fin 2) ≠ 0) (-2))]
    exact hchi2
  have hnoloop1 : ¬ HasLoops M1 := by
    rintro ⟨i, u, hu⟩
    have hi0 : i = 0 := Subsingleton.elim i 0; subst hi0
    change M1 *ᵥ u = Pi.single 0 1 at hu
    have h0 := congrFun hu 0
    simp only [M1, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.single_eq_same] at h0
    omega
  have hhom : sacgGraph M →g sacgGraph M1 := by
    have heq : (Matrix.of fun (j : Fin 1) c ↦
        ∑ i : Fin 2 with (![0, 0] : Fin 2 → Fin 1) i = j, M i c) = M1 := by
      ext j c
      have hj0 : j = 0 := Subsingleton.elim j 0; subst hj0
      fin_cases c <;> simp [M, M1, Finset.sum_filter, Fin.sum_univ_two]
    have hn' : ¬ HasLoops (Matrix.of fun (j : Fin 1) c ↦
        ∑ i : Fin 2 with (![0, 0] : Fin 2 → Fin 1) i = j, M i c) := by rwa [heq]
    exact (sacgGraphIsoOfSubgroupEq (by rw [heq])).toHom.comp
      (sacgGraph_rowSum_hom (![0, 0] : Fin 2 → Fin 1) M hn')
  have hle3 : (sacgGraph M).chromaticNumber ≤ 3 := by
    calc
      (sacgGraph M).chromaticNumber ≤ (sacgGraph M1).chromaticNumber :=
        SimpleGraph.chromaticNumber_mono_of_hom hhom
      _ = 3 := hchi1
  have hnoloopM : ¬ HasLoops M := by
    rintro ⟨i, u, hu⟩
    change M *ᵥ u = Pi.single i 1 at hu
    have h0 := congrFun hu 0
    have h1 := congrFun hu 1
    fin_cases i
    · simp only [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Pi.single_apply] at h0 h1
      norm_num at h0 h1
      omega
    · simp only [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Pi.single_apply] at h0 h1
      norm_num at h0 h1
      omega
  have hnot2 : ¬ (sacgGraph M).IsBipartite := by
    rw [isBipartite_iff_even_colSum M hnoloopM]
    intro heven
    have hcol1 := heven 1
    rw [Fin.sum_univ_two] at hcol1
    change Even ((21 : ℤ) + 4) at hcol1
    exact absurd hcol1 (by decide)
  rw [← SimpleGraph.chromaticNumber_le_two_iff_isBipartite] at hnot2
  have h3le : (3 : ℕ∞) ≤ (sacgGraph M).chromaticNumber := by
    rcases le_or_gt (3 : ℕ∞) (sacgGraph M).chromaticNumber with h | h
    · exact h
    · exfalso; apply hnot2
      have hlt : (sacgGraph M).chromaticNumber < 2 + 1 := by
        simpa only [show (2 : ℕ∞) + 1 = 3 by norm_num] using h
      exact Order.le_of_lt_add_one hlt
  exact le_antisymm hle3 h3le

/-! ### Four-Colorability of Circulants $\mathrm{Cay}(\mathbb{Z}/N\mathbb{Z}, \{\pm 1, \pm 2\})$ -/

private theorem zmod_one_two_colorable_four_of_mod3_eq_zero {N : ℕ} (hmod : N % 3 = 0) :
    (SimpleGraph.addCayley {g : ZMod N | g = 1 ∨ g = -1 ∨ g = 2 ∨ g = -2}).Colorable 4 := by
  have hdvd : 3 ∣ N := Nat.dvd_of_mod_eq_zero hmod
  let φ : ZMod N →+ ZMod 3 := (ZMod.castHom hdvd (ZMod 3)).toAddMonoidHom
  refine ⟨SimpleGraph.Coloring.mk (fun z ↦ ⟨(φ z).val, by
    have := ZMod.val_lt (φ z); omega⟩) ?_⟩
  intro x y hadj hcol
  rw [SimpleGraph.addCayley_adj] at hadj
  have hv : (φ x).val = (φ y).val := congrArg (Fin.val (n := 4)) hcol
  have hφ : φ x = φ y := ZMod.val_injective 3 hv
  have hsub : φ (-x + y) = 0 := by rw [map_add, map_neg, hφ, neg_add_cancel]
  have h1 : φ (1 : ZMod N) = 1 := map_one (ZMod.castHom hdvd (ZMod 3))
  have h2 : φ (2 : ZMod N) = 2 := by
    change (ZMod.castHom hdvd (ZMod 3)) 2 = 2
    rw [show (2 : ZMod N) = 1 + 1 by norm_num, map_add, map_one]; norm_num
  rcases hadj with ⟨_, (h | h | h | h) | (h | h | h | h)⟩
  · rw [h, h1] at hsub; exact absurd hsub (by decide)
  · rw [h, map_neg, h1] at hsub; exact absurd hsub (by decide)
  · rw [h, h2] at hsub; exact absurd hsub (by decide)
  · rw [h, map_neg, h2] at hsub; exact absurd hsub (by decide)
  · have h' : -x + y = -(1 : ZMod N) := by linear_combination -h
    rw [h', map_neg, h1] at hsub; exact absurd hsub (by decide)
  · have h' : -x + y = (1 : ZMod N) := by linear_combination -h
    rw [h', h1] at hsub; exact absurd hsub (by decide)
  · have h' : -x + y = -(2 : ZMod N) := by linear_combination -h
    rw [h', map_neg, h2] at hsub; exact absurd hsub (by decide)
  · have h' : -x + y = (2 : ZMod N) := by linear_combination -h
    rw [h', h2] at hsub; exact absurd hsub (by decide)

private theorem colorable_four_of_steps {N : ℕ} (c : ZMod N → Fin 4)
    (h1 : ∀ z : ZMod N, c (z + 1) ≠ c z) (h2 : ∀ z : ZMod N, c (z + 2) ≠ c z) :
    (SimpleGraph.addCayley {g : ZMod N | g = 1 ∨ g = -1 ∨ g = 2 ∨ g = -2}).Colorable 4 := by
  refine ⟨SimpleGraph.Coloring.mk c ?_⟩
  intro x y hadj
  rw [SimpleGraph.addCayley_adj] at hadj
  rcases hadj with ⟨_, (h | h | h | h) | (h | h | h | h)⟩
  · have : y = x + 1 := by linear_combination h
    subst this; exact (h1 x).symm
  · have : x = y + 1 := by linear_combination -h
    subst this; exact h1 y
  · have : y = x + 2 := by linear_combination h
    subst this; exact (h2 x).symm
  · have : x = y + 2 := by linear_combination -h
    subst this; exact h2 y
  · have : x = y + 1 := by linear_combination h
    subst this; exact h1 y
  · have : y = x + 1 := by linear_combination -h
    subst this; exact (h1 x).symm
  · have : x = y + 2 := by linear_combination h
    subst this; exact h2 y
  · have : y = x + 2 := by linear_combination -h
    subst this; exact (h2 x).symm

private theorem zmod_one_two_colorable_four_of_mod3_eq_one {N : ℕ} (hN : 7 ≤ N)
    (hmod : N % 3 = 1) :
    (SimpleGraph.addCayley {g : ZMod N | g = 1 ∨ g = -1 ∨ g = 2 ∨ g = -2}).Colorable 4 := by
  have : NeZero N := ⟨by omega⟩
  let col : ℕ → Fin 4 := fun n ↦
    if n = N - 1 then 3 else ⟨n % 3, Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)⟩
  have hcol_ne3 : ∀ n, n ≠ N - 1 → col n ≠ 3 := fun n hn heq ↦ by
    dsimp [col] at heq
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn] at heq
    have hv := congrArg Fin.val heq
    simp at hv
    omega
  have h1val : (1 : ZMod N).val = 1 := by
    rw [← Nat.cast_one, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have h2val : (2 : ZMod N).val = 2 := by
    have : (2 : ZMod N) = ((2 : ℕ) : ZMod N) := rfl
    rw [this, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  refine colorable_four_of_steps (fun z ↦ col z.val) ?_ ?_
  · intro z
    have hlt := ZMod.val_lt z
    have hadd : (z + 1).val = if z.val + 1 = N then 0 else z.val + 1 := by
      rw [ZMod.val_add, h1val]
      split_ifs with h
      · simp [h]
      · rw [Nat.mod_eq_of_lt (by omega)]
    rw [hadd]
    by_cases hz : z.val + 1 = N
    · simp only [hz, ↓reduceIte]
      have hL : col 0 ≠ 3 := hcol_ne3 0 (by omega)
      have hR : col z.val = 3 := by dsimp [col]; simp [show z.val = N - 1 by omega]
      rw [hR]; exact hL
    · simp only [hz, ↓reduceIte]
      by_cases hnext : z.val + 1 = N - 1
      · have hL : col (z.val + 1) = 3 := by dsimp [col]; simp [hnext]
        have hR : col z.val ≠ 3 := hcol_ne3 z.val (by omega)
        rw [hL]; exact hR.symm
      · dsimp [col]
        simp only [hnext, show z.val ≠ N - 1 by omega, ↓reduceIte]
        intro heq
        have hv := congrArg Fin.val heq
        simp at hv; omega
  · intro z
    have hlt := ZMod.val_lt z
    have hadd : (z + 2).val = if z.val + 2 < N then z.val + 2 else z.val + 2 - N := by
      rw [ZMod.val_add, h2val]
      split_ifs with h
      · rw [Nat.mod_eq_of_lt h]
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hadd]
    by_cases hlt2 : z.val + 2 < N
    · simp only [hlt2, ↓reduceIte]
      by_cases hnext : z.val + 2 = N - 1
      · have hL : col (z.val + 2) = 3 := by dsimp [col]; simp [hnext]
        have hR : col z.val ≠ 3 := hcol_ne3 z.val (by omega)
        rw [hL]; exact hR.symm
      · dsimp [col]
        simp only [hnext, show z.val ≠ N - 1 by omega, ↓reduceIte]
        intro heq
        have hv := congrArg Fin.val heq
        simp at hv; omega
    · simp only [hlt2, ↓reduceIte]
      by_cases hlast : z.val = N - 1
      · have hL : col (z.val + 2 - N) ≠ 3 := hcol_ne3 (z.val + 2 - N) (by omega)
        have hR : col z.val = 3 := by dsimp [col]; simp [hlast]
        rw [hR]; exact hL
      · have hz_eq : z.val = N - 2 := by omega
        rw [hz_eq]
        have hsub : N - 2 + 2 - N = 0 := by omega
        rw [hsub]
        dsimp [col]
        simp only [show (0 : ℕ) ≠ N - 1 by omega, show N - 2 ≠ N - 1 by omega, ↓reduceIte]
        intro heq
        have hv := congrArg Fin.val heq
        simp at hv; omega

private theorem zmod_one_two_colorable_four_of_mod3_eq_two {N : ℕ} (hN : 8 ≤ N)
    (hmod : N % 3 = 2) :
    (SimpleGraph.addCayley {g : ZMod N | g = 1 ∨ g = -1 ∨ g = 2 ∨ g = -2}).Colorable 4 := by
  have : NeZero N := ⟨by omega⟩
  let tail : ℕ → Fin 4 := fun t ↦
    if t = 0 then 0 else if t = 1 then 3 else if t = 2 then 1 else if t = 3 then 2 else 3
  let col : ℕ → Fin 4 := fun n ↦
    if n + 5 < N then ⟨n % 3, Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)⟩
    else tail (n + 5 - N)
  have htail : ∀ n, N - 5 ≤ n → n < N →
      col n = tail (n + 5 - N) := fun n h1 h2 ↦ by
    dsimp [col]; simp [show ¬ n + 5 < N by omega]
  have hmain : ∀ n, n + 5 < N →
      col n = ⟨n % 3, Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)⟩ := fun n h ↦ by
    dsimp [col]; simp [h]
  have h1val : (1 : ZMod N).val = 1 := by
    rw [← Nat.cast_one, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have h2val : (2 : ZMod N).val = 2 := by
    have : (2 : ZMod N) = ((2 : ℕ) : ZMod N) := rfl
    rw [this, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  refine colorable_four_of_steps (fun z ↦ col z.val) ?_ ?_
  · intro z
    have hlt := ZMod.val_lt z
    have hadd : (z + 1).val = if z.val + 1 = N then 0 else z.val + 1 := by
      rw [ZMod.val_add, h1val]
      split_ifs with h
      · simp [h]
      · rw [Nat.mod_eq_of_lt (by omega)]
    rw [hadd]
    by_cases hz6 : z.val + 6 < N
    · simp only [show z.val + 1 ≠ N by omega, ↓reduceIte]
      rw [hmain (z.val + 1) (by omega), hmain z.val (by omega)]
      intro heq; have hv := congrArg Fin.val heq; simp at hv; omega
    · have hz_cases : z.val = N - 6 ∨ z.val = N - 5 ∨ z.val = N - 4 ∨
          z.val = N - 3 ∨ z.val = N - 2 ∨ z.val = N - 1 := by omega
      rcases hz_cases with h | h | h | h | h | h <;> rw [h]
      · simp only [show N - 6 + 1 ≠ N by omega, ↓reduceIte]
        rw [htail (N - 6 + 1) (by omega) (by omega), hmain (N - 6) (by omega)]
        have hrem : (N - 6) % 3 = 2 := by omega
        rw [show N - 6 + 1 + 5 - N = 0 by omega]
        simp [tail, hrem, Fin.ext_iff]
      · simp only [show N - 5 + 1 ≠ N by omega, ↓reduceIte]
        rw [htail (N - 5 + 1) (by omega) (by omega), htail (N - 5) (by omega) (by omega)]
        rw [show N - 5 + 1 + 5 - N = 1 by omega, show N - 5 + 5 - N = 0 by omega]
        decide
      · simp only [show N - 4 + 1 ≠ N by omega, ↓reduceIte]
        rw [htail (N - 4 + 1) (by omega) (by omega), htail (N - 4) (by omega) (by omega)]
        rw [show N - 4 + 1 + 5 - N = 2 by omega, show N - 4 + 5 - N = 1 by omega]
        decide
      · simp only [show N - 3 + 1 ≠ N by omega, ↓reduceIte]
        rw [htail (N - 3 + 1) (by omega) (by omega), htail (N - 3) (by omega) (by omega)]
        rw [show N - 3 + 1 + 5 - N = 3 by omega, show N - 3 + 5 - N = 2 by omega]
        decide
      · simp only [show N - 2 + 1 ≠ N by omega, ↓reduceIte]
        rw [htail (N - 2 + 1) (by omega) (by omega), htail (N - 2) (by omega) (by omega)]
        rw [show N - 2 + 1 + 5 - N = 4 by omega, show N - 2 + 5 - N = 3 by omega]
        decide
      · simp only [show N - 1 + 1 = N by omega, ↓reduceIte]
        rw [hmain 0 (by omega), htail (N - 1) (by omega) (by omega)]
        rw [show N - 1 + 5 - N = 4 by omega]
        simp [tail, Fin.ext_iff]
  · intro z
    have hlt := ZMod.val_lt z
    have hadd : (z + 2).val = if z.val + 2 < N then z.val + 2 else z.val + 2 - N := by
      rw [ZMod.val_add, h2val]
      split_ifs with h
      · rw [Nat.mod_eq_of_lt h]
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hadd]
    by_cases hz7 : z.val + 7 < N
    · simp only [show z.val + 2 < N by omega, ↓reduceIte]
      rw [hmain (z.val + 2) (by omega), hmain z.val (by omega)]
      intro heq; have hv := congrArg Fin.val heq; simp at hv; omega
    · have hz_cases : z.val = N - 7 ∨ z.val = N - 6 ∨ z.val = N - 5 ∨ z.val = N - 4 ∨
          z.val = N - 3 ∨ z.val = N - 2 ∨ z.val = N - 1 := by omega
      rcases hz_cases with h | h | h | h | h | h | h <;> rw [h]
      · simp only [show N - 7 + 2 < N by omega, ↓reduceIte]
        rw [htail (N - 7 + 2) (by omega) (by omega), hmain (N - 7) (by omega)]
        have hrem : (N - 7) % 3 = 1 := by omega
        rw [show N - 7 + 2 + 5 - N = 0 by omega]
        simp [tail, hrem]
      · simp only [show N - 6 + 2 < N by omega, ↓reduceIte]
        rw [htail (N - 6 + 2) (by omega) (by omega), hmain (N - 6) (by omega)]
        have hrem : (N - 6) % 3 = 2 := by omega
        rw [show N - 6 + 2 + 5 - N = 1 by omega]
        simp [tail, hrem, Fin.ext_iff]
      · simp only [show N - 5 + 2 < N by omega, ↓reduceIte]
        rw [htail (N - 5 + 2) (by omega) (by omega), htail (N - 5) (by omega) (by omega)]
        rw [show N - 5 + 2 + 5 - N = 2 by omega, show N - 5 + 5 - N = 0 by omega]
        decide
      · simp only [show N - 4 + 2 < N by omega, ↓reduceIte]
        rw [htail (N - 4 + 2) (by omega) (by omega), htail (N - 4) (by omega) (by omega)]
        rw [show N - 4 + 2 + 5 - N = 3 by omega, show N - 4 + 5 - N = 1 by omega]
        decide
      · simp only [show N - 3 + 2 < N by omega, ↓reduceIte]
        rw [htail (N - 3 + 2) (by omega) (by omega), htail (N - 3) (by omega) (by omega)]
        rw [show N - 3 + 2 + 5 - N = 4 by omega, show N - 3 + 5 - N = 2 by omega]
        decide
      · simp only [show ¬ N - 2 + 2 < N by omega, ↓reduceIte]
        rw [show N - 2 + 2 - N = 0 by omega, hmain 0 (by omega),
          htail (N - 2) (by omega) (by omega)]
        rw [show N - 2 + 5 - N = 3 by omega]
        simp [tail, Fin.ext_iff]
      · simp only [show ¬ N - 1 + 2 < N by omega, ↓reduceIte]
        rw [show N - 1 + 2 - N = 1 by omega, hmain 1 (by omega),
          htail (N - 1) (by omega) (by omega)]
        rw [show N - 1 + 5 - N = 4 by omega]
        simp [tail, Fin.ext_iff]

/-- Every circulant Cayley graph $\mathrm{Cay}(\mathbb{Z}/N\mathbb{Z}, \{\pm 1, \pm 2\})$ with
$N \ge 4$ and $N \neq 5$ is $4$-colorable. -/
theorem zmod_one_two_colorable_four {N : ℕ} (hN : 4 ≤ N) (hN5 : N ≠ 5) :
    (SimpleGraph.addCayley {g : ZMod N | g = 1 ∨ g = -1 ∨ g = 2 ∨ g = -2}).Colorable 4 := by
  by_cases hN4 : N = 4
  · subst hN4
    refine ⟨SimpleGraph.Coloring.mk (fun z ↦ ⟨z.val, ZMod.val_lt z⟩) ?_⟩
    intro x y hadj hcol
    rw [SimpleGraph.addCayley_adj] at hadj
    exact hadj.1 (ZMod.val_injective 4 (congrArg Fin.val hcol))
  · rcases (by omega : N % 3 = 0 ∨ N % 3 = 1 ∨ N % 3 = 2) with hm | hm | hm
    · exact zmod_one_two_colorable_four_of_mod3_eq_zero hm
    · exact zmod_one_two_colorable_four_of_mod3_eq_one (by omega) hm
    · exact zmod_one_two_colorable_four_of_mod3_eq_two (by omega) hm

end Papers.arxiv_2511_10813
