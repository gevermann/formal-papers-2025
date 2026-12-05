module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenzie Fontenot, Iris Nguyen, and Cody
   Olsen, "A Classification of Winning Sets of Cops in \mathbb{Z}^n", arXiv:2509.03464
   (2025-09-03), https://arxiv.org/abs/2509.03464. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Grid.IntLattice
public import PaperLib.Combinatorics.SimpleGraph.CopNumber
public import Mathlib.Topology.Instances.RealVectorSpace

/-!
# Core Definitions for Winning Sets of Cops in $\mathbb{Z}^n$

Core definitions and definitional API lemmas for Fontenot, Nguyen, and Olsen,
*"A Classification of Winning Sets of Cops in $\mathbb{Z}^n$"* (`arXiv:2509.03464v1`, 2025-09-03).
-/

public section

namespace Papers.arxiv_2509_03464

open Combinatorics.Grid
open scoped Function

/-- The countably infinite star graph on `ℕ` centered at `0`. -/
@[expose] def natStarGraph : SimpleGraph ℕ where
  Adj u v := (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0)
  symm.symm _ _ h := h.symm
  loopless.irrefl _ h := by rcases h with ⟨rfl, hne⟩ | ⟨rfl, hne⟩ <;> exact hne rfl

@[simp, grind =]
lemma natStarGraph_adj {u v : ℕ} :
    natStarGraph.Adj u v ↔ (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0) := Iff.rfl

/-- The finite-box density ratio $|A \cap [-m, m]^n| / |[-m, m]^n|$ on $\mathbb{Z}^n$. -/
noncomputable def densityRatio {n : ℕ} (A : Set (Fin n → ℤ)) (m : ℕ) : ℝ := by
  classical
  exact (((intLInfBall (0 : Fin n → ℤ) m).filter (· ∈ A)).card : ℝ) /
    ((intLInfBall (0 : Fin n → ℤ) m).card : ℝ)

lemma densityRatio_def {n : ℕ} (A : Set (Fin n → ℤ)) [DecidablePred (· ∈ A)] (m : ℕ) :
    densityRatio A m =
      (((intLInfBall (0 : Fin n → ℤ) m).filter (· ∈ A)).card : ℝ) /
        ((intLInfBall (0 : Fin n → ℤ) m).card : ℝ) := by
  classical
  dsimp only [densityRatio]
  congr 1
  norm_cast
  congr 1
  ext x
  simp

/-- Asymptotic box density $d_A = \lim_{m \to \infty} |A \cap [-m, m]^n| / |[-m, m]^n|$. -/
@[expose] def HasDensity {n : ℕ} (A : Set (Fin n → ℤ)) (d : ℝ) : Prop :=
  Filter.Tendsto (densityRatio A) Filter.atTop (nhds d)

@[simp, grind =]
lemma hasDensity_iff {n : ℕ} {A : Set (Fin n → ℤ)} {d : ℝ} :
    HasDensity A d ↔ Filter.Tendsto (densityRatio A) Filter.atTop (nhds d) := Iff.rfl

/-- The upper half-plane $\{(x_0, x_1) \in \mathbb{Z}^2 \mid 0 \le x_1\}$. -/
@[expose] def upperHalfPlane : Set (Fin 2 → ℤ) :=
  {x | 0 ≤ x 1}

@[simp, grind =]
lemma mem_upperHalfPlane {x : Fin 2 → ℤ} : x ∈ upperHalfPlane ↔ 0 ≤ x 1 := Iff.rfl

/-- The union of even horizontal lines $\{(x_0, x_1) \in \mathbb{Z}^2 \mid \mathrm{Even}(x_1)\}$. -/
@[expose] def evenLines : Set (Fin 2 → ℤ) :=
  {x | Even (x 1)}

@[simp, grind =]
lemma mem_evenLines {x : Fin 2 → ℤ} : x ∈ evenLines ↔ Even (x 1) := Iff.rfl

/-- The exponential axis cop configuration $\{\pm 2^m e_i \mid 0 \le i < n,\, 1 \le m\}$. -/
@[expose] def expAxisCopSet (n : ℕ) : Set (Fin n → ℤ) :=
  {x | ∃ (i : Fin n) (m : ℕ), 1 ≤ m ∧
    (x = intAxisPoint n i (2 ^ m : ℤ) ∨ x = -intAxisPoint n i (2 ^ m : ℤ))}

@[simp, grind =]
lemma mem_expAxisCopSet {n : ℕ} {x : Fin n → ℤ} :
    x ∈ expAxisCopSet n ↔
      ∃ (i : Fin n) (m : ℕ), 1 ≤ m ∧
        (x = intAxisPoint n i (2 ^ m : ℤ) ∨ x = -intAxisPoint n i (2 ^ m : ℤ)) := Iff.rfl

/-- A cop at `c` has coordinate matched a robber at `r` along axis `i` if `r k = c k`
for all `k ≠ i`. -/
@[expose] def CoordinateMatchedAlong {n : ℕ} (i : Fin n) (c r : Fin n → ℤ) : Prop :=
  ∀ k : Fin n, k ≠ i → r k = c k

@[simp, grind =]
lemma coordinateMatchedAlong_iff {n : ℕ} {i : Fin n} {c r : Fin n → ℤ} :
    CoordinateMatchedAlong i c r ↔ ∀ k : Fin n, k ≠ i → r k = c k := Iff.rfl

/-- A cop at `c` has coordinate matched a robber at `r` along some axis `i`. -/
@[expose] def CoordinateMatched {n : ℕ} (c r : Fin n → ℤ) : Prop :=
  ∃ i : Fin n, CoordinateMatchedAlong i c r

@[simp, grind =]
lemma coordinateMatched_iff {n : ℕ} {c r : Fin n → ℤ} :
    CoordinateMatched c r ↔ ∃ i : Fin n, CoordinateMatchedAlong i c r := Iff.rfl

/-- A robber at `r` is matched along axis `i` by `c` if cops `a, b` coordinate match `r`
along `i` and satisfy `c b i ≤ r i ≤ c a i`. -/
@[expose] def IsMatchedAlong {n : ℕ} {ι : Type*} (c : ι → Fin n → ℤ) (r : Fin n → ℤ)
    (i : Fin n) : Prop :=
  ∃ a b : ι, CoordinateMatchedAlong i (c a) r ∧ CoordinateMatchedAlong i (c b) r ∧
    c b i ≤ r i ∧ r i ≤ c a i

@[simp, grind =]
lemma isMatchedAlong_iff {n : ℕ} {ι : Type*} {c : ι → Fin n → ℤ} {r : Fin n → ℤ}
    {i : Fin n} :
    IsMatchedAlong c r i ↔
      ∃ a b : ι, CoordinateMatchedAlong i (c a) r ∧ CoordinateMatchedAlong i (c b) r ∧
        c b i ≤ r i ∧ r i ≤ c a i := Iff.rfl

/-- The $\ell_1$-cone invariant along axis `i` and sign `pos` for cop `c` relative to `r`. -/
@[expose] def InL1Cone {n : ℕ} (i : Fin n) (pos : Bool) (c r : Fin n → ℤ) : Prop :=
  if pos then
    (∑ j ∈ Finset.univ.erase i, ((c j - r j).natAbs : ℤ)) ≤ c i - r i
  else
    (∑ j ∈ Finset.univ.erase i, ((c j - r j).natAbs : ℤ)) ≤ r i - c i

@[simp, grind =]
lemma inL1Cone_true_iff {n : ℕ} {i : Fin n} {c r : Fin n → ℤ} :
    InL1Cone i true c r ↔
      (∑ j ∈ Finset.univ.erase i, ((c j - r j).natAbs : ℤ)) ≤ c i - r i := Iff.rfl

@[simp, grind =]
lemma inL1Cone_false_iff {n : ℕ} {i : Fin n} {c r : Fin n → ℤ} :
    InL1Cone i false c r ↔
      (∑ j ∈ Finset.univ.erase i, ((c j - r j).natAbs : ℤ)) ≤ r i - c i := Iff.rfl

/-- The positive real pyramid region $\{x \in \mathbb{R}^n \mid \forall i \ne m,\, |x_i| + l \le
x_m\}$. -/
@[expose] def pyramidSetPos (n : ℕ) (m : Fin n) (l : ℤ) : Set (Fin n → ℝ) :=
  {x | ∀ i : Fin n, i ≠ m → |x i| + (l : ℝ) ≤ x m}

@[simp, grind =]
lemma mem_pyramidSetPos {n : ℕ} {m : Fin n} {l : ℤ} {x : Fin n → ℝ} :
    x ∈ pyramidSetPos n m l ↔ ∀ i : Fin n, i ≠ m → |x i| + (l : ℝ) ≤ x m := Iff.rfl

/-- The negative real pyramid region $\{x \in \mathbb{R}^n \mid \forall i \ne m,\, x_m \le
-|x_i| - l\}$. -/
@[expose] def pyramidSetNeg (n : ℕ) (m : Fin n) (l : ℤ) : Set (Fin n → ℝ) :=
  {x | ∀ i : Fin n, i ≠ m → x m ≤ -|x i| - (l : ℝ)}

@[simp, grind =]
lemma mem_pyramidSetNeg {n : ℕ} {m : Fin n} {l : ℤ} {x : Fin n → ℝ} :
    x ∈ pyramidSetNeg n m l ↔ ∀ i : Fin n, i ≠ m → x m ≤ -|x i| - (l : ℝ) := Iff.rfl

/-- The positive integer pyramid boundary $V_{m,l}^+$. -/
@[expose] def pyramidBoundaryPos (n : ℕ) (m : Fin n) (l : ℕ) : Set (Fin n → ℤ) :=
  {x | (fun i ↦ (x i : ℝ)) ∈ frontier (pyramidSetPos n m l)}

lemma pyramidBoundaryPos_def (n : ℕ) (m : Fin n) (l : ℕ) :
    pyramidBoundaryPos n m l =
      {x : Fin n → ℤ | (fun i ↦ (x i : ℝ)) ∈ frontier (pyramidSetPos n m l)} := rfl

/-- The negative integer pyramid boundary $V_{m,l}^-$. -/
@[expose] def pyramidBoundaryNeg (n : ℕ) (m : Fin n) (l : ℕ) : Set (Fin n → ℤ) :=
  {x | (fun i ↦ (x i : ℝ)) ∈ frontier (pyramidSetNeg n m l)}

lemma pyramidBoundaryNeg_def (n : ℕ) (m : Fin n) (l : ℕ) :
    pyramidBoundaryNeg n m l =
      {x : Fin n → ℤ | (fun i ↦ (x i : ℝ)) ∈ frontier (pyramidSetNeg n m l)} := rfl

/-- The positive real $\ell_1$-cone region $\{x \in \mathbb{R}^n \mid \sum_{i \ne m} |x_i| + l \le
x_m\}$. -/
@[expose] def l1ConeSetPos (n : ℕ) (m : Fin n) (l : ℤ) : Set (Fin n → ℝ) :=
  {x : Fin n → ℝ | (∑ i ∈ Finset.univ.erase m, |x i|) + (l : ℝ) ≤ x m}

@[simp, grind =]
lemma mem_l1ConeSetPos {n : ℕ} {m : Fin n} {l : ℤ} {x : Fin n → ℝ} :
    x ∈ l1ConeSetPos n m l ↔ (∑ i ∈ Finset.univ.erase m, |x i|) + (l : ℝ) ≤ x m := Iff.rfl

/-- The negative real $\ell_1$-cone region $\{x \in \mathbb{R}^n \mid x_m \le -\sum_{i \ne m} |x_i|
- l\}$. -/
@[expose] def l1ConeSetNeg (n : ℕ) (m : Fin n) (l : ℤ) : Set (Fin n → ℝ) :=
  {x : Fin n → ℝ | x m ≤ -(∑ i ∈ Finset.univ.erase m, |x i|) - (l : ℝ)}

@[simp, grind =]
lemma mem_l1ConeSetNeg {n : ℕ} {m : Fin n} {l : ℤ} {x : Fin n → ℝ} :
    x ∈ l1ConeSetNeg n m l ↔ x m ≤ -(∑ i ∈ Finset.univ.erase m, |x i|) - (l : ℝ) := Iff.rfl

/-- The positive integer $\ell_1$-cone boundary $W_{m,l}^+$. -/
@[expose] def l1ConeBoundaryPos (n : ℕ) (m : Fin n) (l : ℕ) : Set (Fin n → ℤ) :=
  {x | (fun i ↦ (x i : ℝ)) ∈ frontier (l1ConeSetPos n m l)}

lemma l1ConeBoundaryPos_def (n : ℕ) (m : Fin n) (l : ℕ) :
    l1ConeBoundaryPos n m l =
      {x : Fin n → ℤ | (fun i ↦ (x i : ℝ)) ∈ frontier (l1ConeSetPos n m l)} := rfl

/-- The negative integer $\ell_1$-cone boundary $W_{m,l}^-$. -/
@[expose] def l1ConeBoundaryNeg (n : ℕ) (m : Fin n) (l : ℕ) : Set (Fin n → ℤ) :=
  {x | (fun i ↦ (x i : ℝ)) ∈ frontier (l1ConeSetNeg n m l)}

lemma l1ConeBoundaryNeg_def (n : ℕ) (m : Fin n) (l : ℕ) :
    l1ConeBoundaryNeg n m l =
      {x : Fin n → ℤ | (fun i ↦ (x i : ℝ)) ∈ frontier (l1ConeSetNeg n m l)} := rfl

/-- A cop set `C : Set V` wins against a family of robbers `r₀ : κ → V` if `C` partitions into
pairwise disjoint subsets `sub k ⊆ C`, each capturing the robber starting at `r₀ k`. -/
@[expose] def IsWinningMultiRobberSet {V : Type*} (G : SimpleGraph V) (C : Set V) {κ : Type*}
    (r₀ : κ → V) : Prop :=
  ∃ sub : κ → Set V,
    (∀ k : κ, sub k ⊆ C) ∧
    Pairwise (Disjoint on sub) ∧
    ∀ k : κ, G.RobberFirstCaptures (Subtype.val : sub k → V) (r₀ k)

@[simp, grind =]
lemma isWinningMultiRobberSet_iff {V : Type*} {G : SimpleGraph V} {C : Set V} {κ : Type*}
    {r₀ : κ → V} :
    IsWinningMultiRobberSet G C r₀ ↔
      ∃ sub : κ → Set V,
        (∀ k : κ, sub k ⊆ C) ∧
        Pairwise (Disjoint on sub) ∧
        ∀ k : κ, G.RobberFirstCaptures (Subtype.val : sub k → V) (r₀ k) := Iff.rfl

end Papers.arxiv_2509_03464
