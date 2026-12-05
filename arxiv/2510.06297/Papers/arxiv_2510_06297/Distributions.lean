module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifeng Chen, J. W. Sanders, "Consciousness
   As Entropy Reduction (Short Version)", arXiv:2510.06297 (v1),
   https://arxiv.org/abs/2510.06297. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_06297.Defs
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Geometry.Convex.ConvexSpace.Barycenter
public import TauCeti.Analysis.Convex.StdSimplex

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Scenario Distributions, Simplex Extreme Points, Marginals, and Worked Examples

Distributional properties, canonical `Convexity.StdSimplex` extreme-point characterization,
multi-channel product and marginal identities (`isUnintegrated_fin_one`), S2C entropy with
general perturbation functionals, channel-scenario counting (`card_scenarios`), and concrete worked
example distributions (`isUnintegrated_vision_feel_product`) for Yifeng Chen and J. W. Sanders
(`arXiv:2510.06297v1`), proved under standard Lean axioms.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2510_06297

open Convexity

/-! ### 1. Subset probability bounds and determined distributions -/

/-- Every subset probability is nonnegative. -/
theorem subsetProb_nonneg {Ω : Type*} (x : StdSimplex ℝ Ω) (S : Finset Ω) :
    0 ≤ subsetProb x S :=
  Finset.sum_nonneg fun r _ ↦ x.weights_nonneg r

/-- Every subset probability on a finite scenario type is at most $1$. -/
theorem subsetProb_le_one {Ω : Type*} [Finite Ω] (x : StdSimplex ℝ Ω) (S : Finset Ω) :
    subsetProb x S ≤ 1 := by
  have := Fintype.ofFinite Ω
  rw [← subsetProb_univ x]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun r _ _ ↦
    x.weights_nonneg r

/-- A scenario distribution is determined if and only if it equals `StdSimplex.single r` for
some scenario `r`. -/
theorem isDetermined_iff_exists_single {Ω : Type*} (x : StdSimplex ℝ Ω) :
    IsDetermined x ↔ ∃ r : Ω, x = StdSimplex.single r := by
  constructor
  · rintro ⟨r, hr1, hr0⟩
    refine ⟨r, ?_⟩
    ext s
    rcases eq_or_ne s r with rfl | hne
    · simp [hr1]
    · simp [hr0 s hne, hne.symm]
  · rintro ⟨r, rfl⟩
    exact isDetermined_single r

/-! ### 2. Canonical standard simplex and extreme-point characterization -/

private lemma eq_single_weights_of_mem_range_weights {Ω : Type*} [Finite Ω] {z : Ω → ℝ}
    (hz : z ∈ Set.range (fun t : StdSimplex ℝ Ω ↦ (t.weights : Ω → ℝ)))
    {r : Ω} (hr : z r = 1) :
    z = (StdSimplex.single (R := ℝ) r).weights := by
  have := Fintype.ofFinite Ω
  classical
  obtain ⟨hz0, hz1⟩ := Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mp hz
  ext s
  rcases eq_or_ne s r with rfl | hne
  · simp [hr]
  · have hsum : z r + z s ≤ ∑ u, z u := by
      simpa [Finset.sum_pair hne.symm] using
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {r, s}) fun u _ _ ↦ hz0 u
    have hzs : z s = 0 := by linarith [hz0 s]
    simp [hzs, hne.symm]

/-- A finite scenario distribution is determined if and only if its weight vector is an extreme
point of the canonical standard simplex `Set.range (fun t : StdSimplex ℝ Ω ↦ ⇑t.weights)`. -/
theorem isDetermined_iff_mem_extremePoints {Ω : Type*} [Finite Ω] (x : StdSimplex ℝ Ω) :
    IsDetermined x ↔
      (x.weights : Ω → ℝ) ∈
        (Set.range fun t : StdSimplex ℝ Ω ↦ (t.weights : Ω → ℝ)).extremePoints ℝ := by
  have := Fintype.ofFinite Ω
  classical
  constructor
  · rw [isDetermined_iff_exists_single]
    rintro ⟨r, rfl⟩
    rw [mem_extremePoints]
    refine ⟨⟨StdSimplex.single r, rfl⟩, fun z₁ hz₁ z₂ hz₂ hseg ↦ ?_⟩
    obtain ⟨hz₁0, hz₁1⟩ := Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mp hz₁
    obtain ⟨hz₂0, hz₂1⟩ := Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mp hz₂
    rcases hseg with ⟨a, b, ha, hb, hab, hcomb⟩
    have hcoord := congr_fun hcomb r
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, StdSimplex.weights_single,
      Finsupp.single_eq_same] at hcoord
    have hz₁_le : z₁ r ≤ 1 := by
      rw [← hz₁1]
      exact Finset.single_le_sum (fun s _ ↦ hz₁0 s) (Finset.mem_univ r)
    have hz₂_le : z₂ r ≤ 1 := by
      rw [← hz₂1]
      exact Finset.single_le_sum (fun s _ ↦ hz₂0 s) (Finset.mem_univ r)
    have hz₁_eq : z₁ r = 1 := by nlinarith
    have hz₂_eq : z₂ r = 1 := by nlinarith
    exact ⟨eq_single_weights_of_mem_range_weights hz₁ hz₁_eq,
      eq_single_weights_of_mem_range_weights hz₂ hz₂_eq⟩
  · intro hx
    have hEq : (Set.range fun t : StdSimplex ℝ Ω ↦ (t.weights : Ω → ℝ)) =
        convexHull ℝ ((fun i : Ω ↦ Pi.single i (1 : ℝ)) '' Set.univ) := by
      ext z
      rw [Convexity.StdSimplex.mem_range_toFun_comp_weights_iff,
        TauCeti.mem_convexHull_pi_single_iff]
      simp
    rw [hEq] at hx
    obtain ⟨r, -, hr⟩ := extremePoints_convexHull_subset hx
    rw [isDetermined_iff_exists_single]
    refine ⟨r, ?_⟩
    ext s
    have hcoord := congr_fun hr s
    simpa [StdSimplex.weights_single, Finsupp.single_apply, Pi.single_apply, eq_comm] using
      hcoord.symm

/-! ### 3. Multi-channel products, unintegrated distributions, and marginals -/

/-- Pointwise evaluation of `channelProd` at any `(n + m)`-channel scenario `z`. -/
theorem channelProd_weights_apply {n m : ℕ} {P : Type*} [Fintype P]
    (x : StdSimplex ℝ (Fin n → P)) (y : StdSimplex ℝ (Fin m → P)) (z : Fin (n + m) → P) :
    (channelProd x y).weights z =
      x.weights (z ∘ Fin.castAdd m) * y.weights (z ∘ Fin.natAdd n) := by
  have hz : Fin.append (z ∘ Fin.castAdd m) (z ∘ Fin.natAdd n) = z :=
    (Fin.appendEquiv n m).apply_symm_apply z
  conv_lhs => rw [← hz]
  exact channelProd_weights_append x y (z ∘ Fin.castAdd m) (z ∘ Fin.natAdd n)

/-- Every determined multi-channel distribution is also an unintegrated product distribution. -/
theorem IsDetermined.isUnintegrated {n : ℕ} {P : Type*} [Fintype P]
    {x : StdSimplex ℝ (Fin n → P)} (hx : IsDetermined x) : IsUnintegrated x := by
  rw [isDetermined_iff_exists_single] at hx
  rcases hx with ⟨r, rfl⟩
  refine ⟨fun i ↦ StdSimplex.single (r i), ?_⟩
  ext s
  simp only [StdSimplex.weights_single, productDist_weights_apply]
  rcases eq_or_ne s r with rfl | hne
  · simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    rw [Finsupp.single_eq_of_ne hne]
    exact (Finset.prod_eq_zero (f := fun j ↦ (Finsupp.single (r j) (1 : ℝ)) (s j))
      (Finset.mem_univ i) (Finsupp.single_eq_of_ne hi)).symm

/-- Pointwise sum formula for `channelMarginal` on channel `i`. -/
theorem channelMarginal_weights_apply {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (x : StdSimplex ℝ (Fin n → P)) (i : Fin n) (p : P) :
    (channelMarginal x i).weights p = ∑ r : Fin n → P, if r i = p then x.weights r else 0 := by
  rw [channelMarginal_def, StdSimplex.weights_map_apply, Finset.sum_filter]

@[simp, grind =]
theorem channelMarginal_productDist {n : ℕ} {P : Type*} [Fintype P]
    (f : Fin n → StdSimplex ℝ P) (i : Fin n) :
    channelMarginal (productDist f) i = f i := by
  classical
  ext p
  rw [channelMarginal_weights_apply]
  simp only [productDist_weights_apply]
  have hfactor : ∀ r : Fin n → P,
      (if r i = p then ∏ j : Fin n, (f j).weights (r j) else 0) =
        ∏ j : Fin n, (if j = i then (if r j = p then (f j).weights (r j) else 0)
          else (f j).weights (r j)) := by
    intro r
    rcases eq_or_ne (r i) p with hri | hri
    · simp only [hri, ↓reduceIte]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rcases eq_or_ne j i with rfl | hji
      · simp [hri]
      · simp [hji]
    · simp only [hri, ↓reduceIte]
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hri])
  simp_rw [hfactor]
  rw [← Fintype.prod_sum (fun j (u : P) ↦
    if j = i then (if u = p then (f j).weights u else 0) else (f j).weights u)]
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hji
    simp [hji, (f j).total_of_fintype]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

/-- Every $1$-channel distribution is trivially unintegrated, factoring through its single-channel
marginal `fun _ ↦ channelMarginal x 0`. -/
theorem isUnintegrated_fin_one {P : Type*} [Fintype P] (x : StdSimplex ℝ (Fin 1 → P)) :
    IsUnintegrated x := by
  classical
  refine ⟨fun _ ↦ channelMarginal x 0, ?_⟩
  ext r
  rw [productDist_weights_apply, Fin.prod_univ_one, channelMarginal_weights_apply,
    Finset.sum_eq_single r]
  · simp
  · intro s _ hsr
    have hne : s 0 ≠ r 0 := fun h ↦ hsr (funext fun i ↦ by rw [Fin.eq_zero i]; exact h)
    simp [hne]
  · intro hr
    exact (hr (Finset.mem_univ r)).elim

/-! ### 4. Weights, S2C general perturbation, support cardinality, and scenario counts -/

/-- `shannonWeights` vanishes on every subset whose cardinality is not $1$. -/
theorem shannonWeights_of_card_ne_one {Ω : Type*} {S : Finset Ω} (h : S.card ≠ 1) :
    shannonWeights S = 0 := by
  rw [shannonWeights_def, ite_eq_right_iff.mpr fun h1 ↦ (h h1).elim]

/-- `shannonWeights` is everywhere nonnegative. -/
theorem shannonWeights_nonneg {Ω : Type*} (S : Finset Ω) : 0 ≤ shannonWeights S := by
  rw [shannonWeights_def]
  split_ifs <;> norm_num

/-- A scenario distribution is determined if and only if its active support has cardinality $1$. -/
theorem isDetermined_iff_card_activeSupport_eq_one {Ω : Type*}
    (x : StdSimplex ℝ Ω) :
    IsDetermined x ↔ (activeSupport x).card = 1 := by
  rw [isDetermined_iff_exists_single, Finset.card_eq_one]
  refine exists_congr fun r ↦ ?_
  rw [activeSupport_def, StdSimplex.support_weights_eq_singleton]

/-- Perturbed S2C entropy $\mathbf{E}_w(x) + \varepsilon(x)$ for a general perturbation
functional $\varepsilon : (\Omega \to \mathbb{R}) \to \mathbb{R}$. -/
@[expose] noncomputable def s2cEntropyGeneral {Ω : Type*} [Fintype Ω]
    (w : Finset Ω → ℝ) (εFun : (Ω → ℝ) → ℝ) (x : StdSimplex ℝ Ω) : ℝ :=
  weightedEntropy w x + εFun x.weights

/-- Defining formula for `s2cEntropyGeneral`. -/
theorem s2cEntropyGeneral_def {Ω : Type*} [Fintype Ω]
    (w : Finset Ω → ℝ) (εFun : (Ω → ℝ) → ℝ) (x : StdSimplex ℝ Ω) :
    s2cEntropyGeneral w εFun x = weightedEntropy w x + εFun x.weights :=
  rfl

/-- The number of $n$-channel scenarios over a finite pattern alphabet `P` is $|P|^n$. -/
theorem card_scenarios (n : ℕ) (P : Type*) [Fintype P] :
    Fintype.card (Fin n → P) = (Fintype.card P) ^ n := by
  rw [Fintype.card_fun, Fintype.card_fin]

/-! ### 5. Concrete worked example distributions -/

/-- Pattern alphabet $\{\mathtt{void}, \mathtt{house}, \mathtt{face}, \mathtt{small},
\mathtt{big}\}$ used in the worked vision and feel examples. -/
inductive ExamplePattern
  /-- Absence of any specific pattern on a channel. -/
  | void
  /-- Visual house pattern. -/
  | house
  /-- Visual face pattern. -/
  | face
  /-- Internal feeling pattern for small size. -/
  | small
  /-- Internal feeling pattern for big size. -/
  | big
  deriving DecidableEq, Repr

/-- Explicit equivalence between `ExamplePattern` and `Fin 5`. -/
def examplePatternEquivFin5 : ExamplePattern ≃ Fin 5 where
  toFun := fun
    | .void => 0
    | .house => 1
    | .face => 2
    | .small => 3
    | .big => 4
  invFun := fun
    | 0 => .void
    | 1 => .house
    | 2 => .face
    | 3 => .small
    | 4 => .big
  left_inv := fun p ↦ by cases p <;> rfl
  right_inv := fun i ↦ by fin_cases i <;> rfl

@[simp, grind =]
theorem examplePatternEquivFin5_apply (p : ExamplePattern) :
    examplePatternEquivFin5 p =
      match p with
      | .void => 0
      | .house => 1
      | .face => 2
      | .small => 3
      | .big => 4 := by
  cases p <;> rfl

@[simp, grind =]
theorem examplePatternEquivFin5_symm_apply (i : Fin 5) :
    examplePatternEquivFin5.symm i =
      match i with
      | 0 => .void
      | 1 => .house
      | 2 => .face
      | 3 => .small
      | 4 => .big := by
  fin_cases i <;> rfl

instance : Fintype ExamplePattern :=
  Fintype.ofEquiv (Fin 5) examplePatternEquivFin5.symm

instance : Nonempty ExamplePattern := ⟨.void⟩

instance : Nontrivial ExamplePattern := ⟨⟨.void, .house, by decide⟩⟩

private lemma sum_examplePattern (f : ExamplePattern → ℝ) :
    ∑ p : ExamplePattern, f p =
      f .void + f .house + f .face + f .small + f .big := by
  rw [← examplePatternEquivFin5.symm.sum_comp f, Fin.sum_univ_five]
  simp [examplePatternEquivFin5, add_assoc]

/-- Single-channel vision distribution
$\{\mathtt{house} \mapsto 1/2, \mathtt{face} \mapsto 1/2\}$. -/
noncomputable def visionDist : StdSimplex ℝ ExamplePattern :=
  mkSimplex
    (fun
      | .house => 1 / 2
      | .face => 1 / 2
      | _ => 0)
    (by intro p; cases p <;> norm_num)
    (by rw [sum_examplePattern]; norm_num)

@[simp, grind =]
theorem visionDist_weights_apply (p : ExamplePattern) :
    visionDist.weights p =
      match p with
      | .house => 1 / 2
      | .face => 1 / 2
      | _ => 0 := by
  rw [visionDist, mkSimplex_weights_apply]
  cases p <;> rfl

/-- Single-channel feel distribution
$\{\mathtt{small} \mapsto 7/10, \mathtt{big} \mapsto 3/10\}$. -/
noncomputable def feelDist : StdSimplex ℝ ExamplePattern :=
  mkSimplex
    (fun
      | .small => 7 / 10
      | .big => 3 / 10
      | _ => 0)
    (by intro p; cases p <;> norm_num)
    (by rw [sum_examplePattern]; norm_num)

@[simp, grind =]
theorem feelDist_weights_apply (p : ExamplePattern) :
    feelDist.weights p =
      match p with
      | .small => 7 / 10
      | .big => 3 / 10
      | _ => 0 := by
  rw [feelDist, mkSimplex_weights_apply]
  cases p <;> rfl

/-- Correlated joint distribution on `ExamplePattern × ExamplePattern` with marginals
`visionDist` and `feelDist` and lower Shannon entropy than `prodDist visionDist feelDist`. -/
noncomputable def correlatedVisionFeel :
    StdSimplex ℝ (ExamplePattern × ExamplePattern) :=
  mkSimplex
    (fun
      | (.house, .small) => 3 / 10
      | (.house, .big) => 2 / 10
      | (.face, .small) => 4 / 10
      | (.face, .big) => 1 / 10
      | _ => 0)
    (by rintro ⟨p, q⟩; cases p <;> cases q <;> norm_num)
    (by
      rw [Fintype.sum_prod_type]
      simp_rw [sum_examplePattern]
      norm_num)

@[simp, grind =]
theorem correlatedVisionFeel_weights_apply (pq : ExamplePattern × ExamplePattern) :
    correlatedVisionFeel.weights pq =
      match pq with
      | (.house, .small) => 3 / 10
      | (.house, .big) => 2 / 10
      | (.face, .small) => 4 / 10
      | (.face, .big) => 1 / 10
      | _ => 0 := by
  rw [correlatedVisionFeel, mkSimplex_weights_apply]
  rcases pq with ⟨p, q⟩
  cases p <;> cases q <;> rfl

/-- Two-channel indexed representation `Fin 2 → ExamplePattern` of `correlatedVisionFeel`. -/
noncomputable def correlatedVisionFeel2 :
    StdSimplex ℝ (Fin 2 → ExamplePattern) :=
  correlatedVisionFeel.map (finTwoArrowEquiv ExamplePattern).symm

@[simp, grind =]
theorem correlatedVisionFeel2_weights_apply (f : Fin 2 → ExamplePattern) :
    correlatedVisionFeel2.weights f = correlatedVisionFeel.weights (f 0, f 1) := by
  simp only [correlatedVisionFeel2, StdSimplex.weights_map]
  have hf := @Finsupp.mapDomain_equiv_apply _ _ _ _
    (finTwoArrowEquiv ExamplePattern).symm correlatedVisionFeel.weights f
  simpa [finTwoArrowEquiv] using hf

/-- Pointwise probability weights of the unintegrated product `prodDist visionDist feelDist`,
matching `main.tex:121`. -/
theorem prodDist_vision_feel_weights (pq : ExamplePattern × ExamplePattern) :
    (prodDist visionDist feelDist).weights pq =
      match pq with
      | (.house, .small) => 35 / 100
      | (.house, .big) => 15 / 100
      | (.face, .small) => 35 / 100
      | (.face, .big) => 15 / 100
      | _ => 0 := by
  rcases pq with ⟨p, q⟩
  rw [prodDist_weights_apply]
  cases p <;> cases q <;> simp <;> norm_num

/-- The two-channel product `productDist ![visionDist, feelDist]` is unintegrated and identifies
with `prodDist visionDist feelDist` under `finTwoArrowEquiv` (`main.tex:124`). -/
theorem isUnintegrated_vision_feel_product :
    IsUnintegrated (productDist ![visionDist, feelDist]) ∧
      (productDist ![visionDist, feelDist]).map (finTwoArrowEquiv ExamplePattern) =
        prodDist visionDist feelDist := by
  refine ⟨isUnintegrated_productDist ![visionDist, feelDist], ?_⟩
  ext ⟨p, q⟩
  have hpq : (p, q) = finTwoArrowEquiv ExamplePattern ![p, q] := by
    simp [finTwoArrowEquiv]
  conv_lhs => rw [hpq]
  rw [StdSimplex.weights_map_apply_of_injective (finTwoArrowEquiv ExamplePattern).injective,
    productDist_weights_apply, Fin.prod_univ_two, prodDist_weights_apply]
  simp

/-- For $n = 2$ channels and $m = |\mathrm{ExamplePattern}| = 5$ patterns, there are $5^2 = 25$
scenarios, refuting the swapped $n^m = 2^5 = 32$ formula printed at `main.tex:177`. -/
theorem card_scenarios_fin2_examplePattern :
    Fintype.card (Fin 2 → ExamplePattern) = 25 ∧
      Fintype.card (Fin 2 → ExamplePattern) ≠ 2 ^ (Fintype.card ExamplePattern) := by
  have hcardP : Fintype.card ExamplePattern = 5 := by
    rw [Fintype.card_congr examplePatternEquivFin5, Fintype.card_fin]
  rw [card_scenarios, hcardP]
  norm_num

end Papers.arxiv_2510_06297
