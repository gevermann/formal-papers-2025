module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krishnendu Chatterjee, Mahdi JafariRaviz,
   Raimundo Saona, Jakub Svoboda, "Value Iteration with Guessing for Markov Chains and Markov
   Decision Processes", arXiv:2505.06769, https://arxiv.org/abs/2505.06769, DOI:
   https://doi.org/10.1007/978-3-031-90653-4_11. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2505_06769/README.md.
-/

public import Papers.arxiv_2505_06769.Defs

/-!
# Initial Vectors, Levels, Induced Objectives, and Absorbing State Reductions

Definitions 1–3 (`main.tex:500–564`), `\Call{Guess}{M, I}` (`main.tex:643`), and Definition 5
(`main.tex:1189–1192`) of `arXiv:2505.06769` under standard Lean axioms:

* Shortest-path BFS level indices and level sets (`MDP.mcNumLevels`, `MDP.mcLevelIndex`,
  `MDP.levelSet`).
* Canonical initial lower and upper vectors (`initialLowerReach`, `initialUpperReach`,
  `initialLowerSSP`, `initialUpperSSP`) and induced-MC objective transports (`ReachObj.induceMC`,
  `SSPObj.induceMC`).
* Single-state and set absorbing reductions (`MDP.makeAbsorbing`, `MDP.makeSetAbsorbing`) and
  positional-strategy restriction/splicing helpers (`MDP.Strategy.makeAbsorbing`,
  `MDP.Strategy.spliceAt`).
-/

public section

noncomputable section

namespace Papers.arxiv_2505_06769

open PaperLib.ProbabilityTheory
open scoped ENNReal NNReal Topology

section InitialVectorsAndReductions

variable {S : Type*} [Fintype S]

/-- Number of BFS levels `mcNumLevels P T` of an MDP/MC `P` (via `numLevels P.mcChain T`,
`main.tex:500–503`). -/
abbrev MDP.mcNumLevels (M : MDP S) (T : Set S) : ℕ :=
  numLevels M.mcChain T

/-- Level index `mcLevelIndex M T s` (`\ell_i`, `main.tex:500–503`) of state `s` in `M`. -/
abbrev MDP.mcLevelIndex (M : MDP S) (T : Set S) (s : S) : ℕ :=
  levelIndex M.mcChain T s

/-- Level set `\ell_i = {s : mcLevelIndex M T s = i}` (`main.tex:500–503`). -/
def MDP.levelSet (M : MDP S) (T : Set S) (i : ℕ) : Finset S := by
  classical
  exact Finset.univ.filter fun s ↦ M.mcLevelIndex T s = i

/-- Membership in `M.levelSet T i` holds iff `M.mcLevelIndex T s = i`. -/
@[simp] theorem MDP.mem_levelSet {M : MDP S} {T : Set S} {i : ℕ} {s : S} :
    s ∈ M.levelSet T i ↔ M.mcLevelIndex T s = i := by
  classical
  simp [MDP.levelSet]

/-- **Initial lower vector `\underline{v_0}` for Weighted Reachability**
(`\label{Result: Initial vectors}`, `main.tex:515–528`): `w(s)` on `T` and `0` on `S \ T`. -/
def initialLowerReach {P : MDP S} (obj : ReachObj P) (s : S) : ℝ :=
  @ite _ (s ∈ obj.target) (Classical.propDecidable _) (obj.weight s) 0

@[simp] theorem initialLowerReach_of_mem {P : MDP S} (obj : ReachObj P) {s : S}
    (hs : s ∈ obj.target) : initialLowerReach obj s = obj.weight s := by
  simp [initialLowerReach, hs]

@[simp] theorem initialLowerReach_of_notMem {P : MDP S} (obj : ReachObj P) {s : S}
    (hs : s ∉ obj.target) : initialLowerReach obj s = 0 := by
  simp [initialLowerReach, hs]

/-- **Initial upper vector `\overline{v_0}` for Weighted Reachability**
(`\label{Result: Initial vectors}`, `main.tex:529–536`): `w(s)` on `T` and `w_max` on `S \ T`. -/
def initialUpperReach {P : MDP S} (obj : ReachObj P) (s : S) : ℝ :=
  @ite _ (s ∈ obj.target) (Classical.propDecidable _) (obj.weight s) obj.wMax

@[simp] theorem initialUpperReach_of_mem {P : MDP S} (obj : ReachObj P) {s : S}
    (hs : s ∈ obj.target) : initialUpperReach obj s = obj.weight s := by
  simp [initialUpperReach, hs]

@[simp] theorem initialUpperReach_of_notMem {P : MDP S} (obj : ReachObj P) {s : S}
    (hs : s ∉ obj.target) : initialUpperReach obj s = obj.wMax := by
  simp [initialUpperReach, hs]

/-- **Initial lower vector `\underline{v_0}` for SSP** (`\label{Result: Initial vectors}`,
`main.tex:515–528`): `w(s)` on `T` and `w_min` on `S \ T`. -/
def initialLowerSSP {P : MDP S} (obj : SSPObj P) (s : S) : ℝ :=
  @ite _ (s ∈ obj.target) (Classical.propDecidable _) (obj.weight s) obj.wMin

@[simp] theorem initialLowerSSP_of_mem {P : MDP S} (obj : SSPObj P) {s : S}
    (hs : s ∈ obj.target) : initialLowerSSP obj s = obj.weight s := by
  simp [initialLowerSSP, hs]

@[simp] theorem initialLowerSSP_of_notMem {P : MDP S} (obj : SSPObj P) {s : S}
    (hs : s ∉ obj.target) : initialLowerSSP obj s = obj.wMin := by
  simp [initialLowerSSP, hs]

/-- **Initial upper vector `\overline{v_0}` for SSP** (`\label{Result: Initial vectors}`,
`main.tex:529–536`) parametrized by a level bound `k`: `w(s)` on `T` and
`w_max * (k + 1) / δ_min ^ k` on `S \ T`. -/
def initialUpperSSP (P : MDP S) (obj : SSPObj P) (k : ℕ) (s : S) : ℝ :=
  @ite _ (s ∈ obj.target) (Classical.propDecidable _) (obj.weight s)
    (obj.wMax * ((k : ℝ) + 1) / P.minTransProb ^ k)

@[simp] theorem initialUpperSSP_of_mem (P : MDP S) (obj : SSPObj P) (k : ℕ) {s : S}
    (hs : s ∈ obj.target) : initialUpperSSP P obj k s = obj.weight s := by
  simp [initialUpperSSP, hs]

@[simp] theorem initialUpperSSP_of_notMem (P : MDP S) (obj : SSPObj P) (k : ℕ) {s : S}
    (hs : s ∉ obj.target) :
    initialUpperSSP P obj k s = obj.wMax * ((k : ℝ) + 1) / P.minTransProb ^ k := by
  simp [initialUpperSSP, hs]

/-- Induced `ReachObj` on `P.induceMC σ` preserving target set and terminal weights. -/
@[expose] def ReachObj.induceMC {P : MDP S} (obj : ReachObj P) (σ : P.Strategy) :
    ReachObj (P.induceMC σ) where
  target := obj.target
  target_nonempty := obj.target_nonempty
  target_absorbing x hx := by
    change (P.induceMC σ).edges x = {x}
    have habs : P.edges x = {x} := obj.target_absorbing x hx
    cases hpx : P.isProb x
    · have hch : σ.choose x = x := by
        have hmem := σ.choose_mem x hpx
        rw [habs] at hmem
        exact Set.mem_singleton_iff.mp hmem
      rw [P.induceMC_edges_of_not_isProb σ hpx, hch]
    · rw [P.induceMC_edges_of_isProb σ hpx, habs]
  weight := obj.weight
  weight_nonneg := obj.weight_nonneg

@[simp] theorem ReachObj.induceMC_target {P : MDP S} (obj : ReachObj P) (σ : P.Strategy) :
    (obj.induceMC σ).target = obj.target := by rfl

@[simp] theorem ReachObj.induceMC_weight {P : MDP S} (obj : ReachObj P) (σ : P.Strategy) :
    (obj.induceMC σ).weight = obj.weight := by rfl

@[simp] theorem ReachObj.induceMC_wMax {P : MDP S} (obj : ReachObj P) (σ : P.Strategy) :
    (obj.induceMC σ).wMax = obj.wMax := by rfl

@[simp] theorem ReachObj.induceMC_wMin {P : MDP S} (obj : ReachObj P) (σ : P.Strategy) :
    (obj.induceMC σ).wMin = obj.wMin := by rfl

@[simp] theorem initialLowerReach_induceMC {P : MDP S} (obj : ReachObj P) (σ : P.Strategy) :
    initialLowerReach (obj.induceMC σ) = initialLowerReach obj := by rfl

@[simp] theorem initialUpperReach_induceMC {P : MDP S} (obj : ReachObj P) (σ : P.Strategy) :
    initialUpperReach (obj.induceMC σ) = initialUpperReach obj := by rfl

/-- Induced `SSPObj` on `P.induceMC σ` preserving target set and state weights. -/
@[expose] def SSPObj.induceMC {P : MDP S} (obj : SSPObj P) (σ : P.Strategy) :
    SSPObj (P.induceMC σ) where
  target := obj.target
  target_nonempty := obj.target_nonempty
  target_absorbing x hx := by
    change (P.induceMC σ).edges x = {x}
    have habs : P.edges x = {x} := obj.target_absorbing x hx
    cases hpx : P.isProb x
    · have hch : σ.choose x = x := by
        have hmem := σ.choose_mem x hpx
        rw [habs] at hmem
        exact Set.mem_singleton_iff.mp hmem
      rw [P.induceMC_edges_of_not_isProb σ hpx, hch]
    · rw [P.induceMC_edges_of_isProb σ hpx, habs]
  weight := obj.weight
  weight_pos := obj.weight_pos

@[simp] theorem SSPObj.induceMC_target {P : MDP S} (obj : SSPObj P) (σ : P.Strategy) :
    (obj.induceMC σ).target = obj.target := by rfl

@[simp] theorem SSPObj.induceMC_weight {P : MDP S} (obj : SSPObj P) (σ : P.Strategy) :
    (obj.induceMC σ).weight = obj.weight := by rfl

@[simp] theorem SSPObj.induceMC_wMax {P : MDP S} (obj : SSPObj P) (σ : P.Strategy) :
    (obj.induceMC σ).wMax = obj.wMax := by rfl

@[simp] theorem SSPObj.induceMC_wMin {P : MDP S} (obj : SSPObj P) (σ : P.Strategy) :
    (obj.induceMC σ).wMin = obj.wMin := by rfl

@[simp] theorem initialLowerSSP_induceMC {P : MDP S} (obj : SSPObj P) (σ : P.Strategy) :
    initialLowerSSP (obj.induceMC σ) = initialLowerSSP obj := by rfl

@[simp] theorem initialUpperSSP_induceMC {P : MDP S} (obj : SSPObj P) (σ : P.Strategy) (k : ℕ) :
    initialUpperSSP (P.induceMC σ) (obj.induceMC σ) k = initialUpperSSP P obj k := by
  ext s
  by_cases hs : s ∈ obj.target <;> simp [hs]

/-- If `P` is contracting on `T`, then `P.induceMC σ` is contracting on `T`. -/
theorem MDP.IsContracting.induceMC {P : MDP S} {T : Set S} (hC : P.IsContracting T)
    (σ : P.Strategy) : (P.induceMC σ).IsContracting T := fun τ ↦ by
  rw [(P.induceMC σ).inducedChain_eq_mcChain (P.isMarkovChain_induceMC σ) τ,
    P.mcChain_induceMC σ]
  exact hC σ

/-- **Reduced MDP / MC** `P.makeAbsorbing s` (`Definition 3`, `main.tex:561–564`; `Definition 5`,
`main.tex:1189–1192`), making state `s` an absorbing state (`E'(s) = {s}`, `δ'(s) = PMF.pure s`). -/
def MDP.makeAbsorbing (P : MDP S) (s : S) : MDP S where
  isProb x := @ite _ (x = s) (Classical.propDecidable _) false (P.isProb x)
  edges x := @ite _ (x = s) (Classical.propDecidable _) {s} (P.edges x)
  prob x := @ite _ (x = s) (Classical.propDecidable _) (PMF.pure s) (P.prob x)
  edges_nonempty x := by
    by_cases hxs : x = s
    · subst hxs; simp
    · simp [hxs, P.edges_nonempty x]
  edges_prob_iff x hx y := by
    have hxs : x ≠ s := fun h ↦ by subst h; simp at hx
    simpa [hxs] using P.edges_prob_iff x (by simpa [hxs] using hx) y

@[simp] theorem MDP.makeAbsorbing_isProb_self (P : MDP S) (s : S) :
    (P.makeAbsorbing s).isProb s = false := by simp [MDP.makeAbsorbing]

@[simp] theorem MDP.makeAbsorbing_isProb_of_ne (P : MDP S) {s x : S} (hx : x ≠ s) :
    (P.makeAbsorbing s).isProb x = P.isProb x := by simp [MDP.makeAbsorbing, hx]

@[simp] theorem MDP.makeAbsorbing_edges_self (P : MDP S) (s : S) :
    (P.makeAbsorbing s).edges s = {s} := by simp [MDP.makeAbsorbing]

@[simp] theorem MDP.makeAbsorbing_edges_of_ne (P : MDP S) {s x : S} (hx : x ≠ s) :
    (P.makeAbsorbing s).edges x = P.edges x := by simp [MDP.makeAbsorbing, hx]

@[simp] theorem MDP.makeAbsorbing_prob_self (P : MDP S) (s : S) :
    (P.makeAbsorbing s).prob s = PMF.pure s := by simp [MDP.makeAbsorbing]

@[simp] theorem MDP.makeAbsorbing_prob_of_ne (P : MDP S) {s x : S} (hx : x ≠ s) :
    (P.makeAbsorbing s).prob x = P.prob x := by simp [MDP.makeAbsorbing, hx]

/-- Making `s` absorbing preserves `IsMarkovChain`. -/
theorem MDP.IsMarkovChain.makeAbsorbing {M : MDP S} (hMC : M.IsMarkovChain) (s : S) :
    (M.makeAbsorbing s).IsMarkovChain := by
  intro x hx
  by_cases hxs : x = s
  · subst hxs
    exact ⟨x, by simp, fun y hy ↦ by simpa using hy⟩
  · simp only [MDP.makeAbsorbing_isProb_of_ne M hxs,
      MDP.makeAbsorbing_edges_of_ne M hxs] at hx ⊢
    exact hMC x hx

/-- On a Markov chain `M`, `(M.makeAbsorbing s).mcChain = reduceChain M.mcChain s`. -/
theorem MDP.mcChain_makeAbsorbing {M : MDP S} (hMC : M.IsMarkovChain) (s : S) :
    (M.makeAbsorbing s).mcChain = reduceChain M.mcChain s := by
  ext x y
  by_cases hxs : x = s
  · subst hxs
    have habs : (M.makeAbsorbing x).IsAbsorbing x := MDP.makeAbsorbing_edges_self M x
    rw [MDP.mcChain_of_isAbsorbing habs, reduceChain_self]
  · rw [reduceChain_of_ne _ hxs]
    cases hpx : M.isProb x
    · obtain ⟨u, hu_mem, _⟩ := hMC x hpx
      rw [MDP.mcChain_of_isMarkovChain_not_isProb (hMC.makeAbsorbing s)
          (by simp [hxs, hpx]) (by simpa [hxs] using hu_mem),
        MDP.mcChain_of_isMarkovChain_not_isProb hMC hpx hu_mem]
    · simp [hxs, hpx]

/-- Restrict a positional strategy `σ` of `P` to a strategy of `P.makeAbsorbing s`. -/
def MDP.Strategy.makeAbsorbing {P : MDP S} (σ : P.Strategy) (s : S) :
    (P.makeAbsorbing s).Strategy where
  choose x := @ite _ (x = s) (Classical.propDecidable _) s (σ.choose x)
  choose_mem x hx := by
    by_cases hxs : x = s
    · subst hxs; simp
    · have hx' : P.isProb x = false := by simpa [hxs] using hx
      simpa [hxs] using σ.choose_mem x hx'
  choose_prob x hx := by
    have hxs : x ≠ s := fun h ↦ by subst h; simp at hx
    have hx' : P.isProb x = true := by simpa [hxs] using hx
    simpa [hxs] using σ.choose_prob x hx'

/-- The chain induced by `σ.makeAbsorbing s` on `P.makeAbsorbing s` equals
`reduceChain (P.inducedChain σ) s`. -/
theorem MDP.inducedChain_strategy_makeAbsorbing {P : MDP S} (σ : P.Strategy) (s : S) :
    (P.makeAbsorbing s).inducedChain (σ.makeAbsorbing s) = reduceChain (P.inducedChain σ) s := by
  ext x y
  by_cases hxs : x = s
  · subst hxs
    have habs : (P.makeAbsorbing x).IsAbsorbing x := MDP.makeAbsorbing_edges_self P x
    rw [(P.makeAbsorbing x).inducedChain_of_isAbsorbing habs, reduceChain_self]
  · rw [reduceChain_of_ne _ hxs]
    cases hpx : P.isProb x <;> simp [MDP.Strategy.makeAbsorbing, hxs, hpx]

/-- Combine a strategy `σ_top` of `P` at state `s` with a strategy `σ_red` of `P.makeAbsorbing s`
outside `s`. -/
def MDP.Strategy.spliceAt {P : MDP S} (s : S) (σ_top : P.Strategy)
    (σ_red : (P.makeAbsorbing s).Strategy) : P.Strategy where
  choose x := @ite _ (x = s) (Classical.propDecidable _) (σ_top.choose s) (σ_red.choose x)
  choose_mem x hx := by
    by_cases hxs : x = s
    · subst hxs; simpa using σ_top.choose_mem x hx
    · have hx' : (P.makeAbsorbing s).isProb x = false := by simp [hxs, hx]
      simpa [hxs] using σ_red.choose_mem x hx'
  choose_prob x hx := by
    by_cases hxs : x = s
    · subst hxs; simpa using σ_top.choose_prob x hx
    · have hx' : (P.makeAbsorbing s).isProb x = true := by simp [hxs, hx]
      simpa [hxs] using σ_red.choose_prob x hx'

/-- `reduceChain` of `MDP.Strategy.spliceAt s σ_top σ_red` recovers `σ_red` on `P.makeAbsorbing s`.
-/
theorem MDP.reduceChain_inducedChain_spliceAt {P : MDP S} (s : S) (σ_top : P.Strategy)
    (σ_red : (P.makeAbsorbing s).Strategy) :
    reduceChain (P.inducedChain (MDP.Strategy.spliceAt s σ_top σ_red)) s =
      (P.makeAbsorbing s).inducedChain σ_red := by
  ext x y
  by_cases hxs : x = s
  · subst hxs
    have habs : (P.makeAbsorbing x).IsAbsorbing x := MDP.makeAbsorbing_edges_self P x
    rw [reduceChain_self, (P.makeAbsorbing x).inducedChain_of_isAbsorbing habs]
  · rw [reduceChain_of_ne _ hxs]
    cases hpx : P.isProb x <;> simp [MDP.Strategy.spliceAt, hxs, hpx]

/-- At state `s`, `MDP.Strategy.spliceAt s σ_top σ_red` transitions identically to `σ_top`. -/
theorem MDP.inducedChain_spliceAt_self {P : MDP S} (s : S) (σ_top : P.Strategy)
    (σ_red : (P.makeAbsorbing s).Strategy) :
    P.inducedChain (MDP.Strategy.spliceAt s σ_top σ_red) s = P.inducedChain σ_top s := by
  cases hps : P.isProb s <;> simp [MDP.Strategy.spliceAt, hps]

/-- Making `s` absorbing preserves `IsContracting` with respect to `insert s T`. -/
theorem MDP.IsContracting.makeAbsorbing {P : MDP S} {T : Set S} (hC : P.IsContracting T) (s : S) :
    (P.makeAbsorbing s).IsContracting (insert s T) := by
  intro σ'
  let σ : P.Strategy := MDP.Strategy.spliceAt s (Classical.arbitrary P.Strategy) σ'
  rw [← MDP.reduceChain_inducedChain_spliceAt s (Classical.arbitrary P.Strategy) σ']
  exact (hC σ).insert_reduceChain s

/-- Transforming a set `I : Set S` of states into absorbing states (`\Call{Guess}{M, I}`,
`main.tex:643`). -/
def MDP.makeSetAbsorbing (P : MDP S) (I : Set S) : MDP S where
  isProb x := @ite _ (x ∈ I) (Classical.propDecidable _) false (P.isProb x)
  edges x := @ite _ (x ∈ I) (Classical.propDecidable _) {x} (P.edges x)
  prob x := @ite _ (x ∈ I) (Classical.propDecidable _) (PMF.pure x) (P.prob x)
  edges_nonempty x := by
    by_cases hx : x ∈ I
    · simp [hx]
    · simp [hx, P.edges_nonempty x]
  edges_prob_iff x hx y := by
    have hxI : x ∉ I := fun h ↦ by simp [h] at hx
    simpa [hxI] using P.edges_prob_iff x (by simpa [hxI] using hx) y

@[simp] theorem MDP.makeSetAbsorbing_isProb_of_mem (P : MDP S) {I : Set S} {x : S} (hx : x ∈ I) :
    (P.makeSetAbsorbing I).isProb x = false := by simp [MDP.makeSetAbsorbing, hx]

@[simp] theorem MDP.makeSetAbsorbing_isProb_of_notMem (P : MDP S) {I : Set S} {x : S}
    (hx : x ∉ I) : (P.makeSetAbsorbing I).isProb x = P.isProb x := by
  simp [MDP.makeSetAbsorbing, hx]

@[simp] theorem MDP.makeSetAbsorbing_edges_of_mem (P : MDP S) {I : Set S} {x : S} (hx : x ∈ I) :
    (P.makeSetAbsorbing I).edges x = {x} := by simp [MDP.makeSetAbsorbing, hx]

@[simp] theorem MDP.makeSetAbsorbing_edges_of_notMem (P : MDP S) {I : Set S} {x : S}
    (hx : x ∉ I) : (P.makeSetAbsorbing I).edges x = P.edges x := by
  simp [MDP.makeSetAbsorbing, hx]

@[simp] theorem MDP.makeSetAbsorbing_prob_of_mem (P : MDP S) {I : Set S} {x : S} (hx : x ∈ I) :
    (P.makeSetAbsorbing I).prob x = PMF.pure x := by simp [MDP.makeSetAbsorbing, hx]

@[simp] theorem MDP.makeSetAbsorbing_prob_of_notMem (P : MDP S) {I : Set S} {x : S}
    (hx : x ∉ I) : (P.makeSetAbsorbing I).prob x = P.prob x := by
  simp [MDP.makeSetAbsorbing, hx]

@[simp] theorem MDP.makeSetAbsorbing_empty (P : MDP S) : P.makeSetAbsorbing ∅ = P :=
  MDP.ext (funext fun x ↦ by simp) (funext fun x ↦ Set.ext fun y ↦ by simp)
    (funext fun x ↦ PMF.ext fun y ↦ by simp)

@[simp] theorem MDP.makeSetAbsorbing_union (P : MDP S) (I J : Set S) :
    (P.makeSetAbsorbing I).makeSetAbsorbing J = P.makeSetAbsorbing (I ∪ J) :=
  MDP.ext (funext fun x ↦ by by_cases hx1 : x ∈ I <;> by_cases hx2 : x ∈ J <;> simp [hx1, hx2])
    (funext fun x ↦ Set.ext fun y ↦ by
      by_cases hx1 : x ∈ I <;> by_cases hx2 : x ∈ J <;> simp [hx1, hx2])
    (funext fun x ↦ PMF.ext fun y ↦ by
      by_cases hx1 : x ∈ I <;> by_cases hx2 : x ∈ J <;> simp [hx1, hx2])

/-- `M.makeSetAbsorbing I` preserves `IsMarkovChain`. -/
theorem MDP.IsMarkovChain.makeSetAbsorbing {M : MDP S} (hMC : M.IsMarkovChain) (I : Set S) :
    (M.makeSetAbsorbing I).IsMarkovChain := by
  intro x hx
  by_cases hxI : x ∈ I
  · exact ⟨x, by simp [hxI], fun y hy ↦ by simpa [hxI] using hy⟩
  · simp only [MDP.makeSetAbsorbing_isProb_of_notMem M hxI,
      MDP.makeSetAbsorbing_edges_of_notMem M hxI] at hx ⊢
    exact hMC x hx

/-- Outside `I`, `(M.makeSetAbsorbing I).mcChain` agrees with `M.mcChain`. -/
@[simp] theorem MDP.mcChain_makeSetAbsorbing_of_notMem {M : MDP S} (hMC : M.IsMarkovChain)
    {I : Set S} {x : S} (hx : x ∉ I) :
    (M.makeSetAbsorbing I).mcChain x = M.mcChain x := by
  cases hpx : M.isProb x
  · obtain ⟨u, hu_mem, _⟩ := hMC x hpx
    rw [MDP.mcChain_of_isMarkovChain_not_isProb (hMC.makeSetAbsorbing I)
        (by simp [hx, hpx]) (by simpa [hx] using hu_mem),
      MDP.mcChain_of_isMarkovChain_not_isProb hMC hpx hu_mem]
  · simp [hx, hpx]

/-- `P.makeSetAbsorbing I` preserves `IsContracting` on `T ∪ I`. -/
theorem MDP.IsContracting.makeSetAbsorbing {P : MDP S} {T : Set S} (hC : P.IsContracting T)
    (I : Set S) : (P.makeSetAbsorbing I).IsContracting (T ∪ I) := by
  intro σ' x
  let σ : P.Strategy :=
    { choose := fun z ↦
        @ite _ (z ∈ I) (Classical.propDecidable _)
          (if P.isProb z = true then z else (P.edges_nonempty z).some)
          (σ'.choose z)
      choose_mem := fun z hz ↦ by
        by_cases hzI : z ∈ I
        · simp [hzI, hz, (P.edges_nonempty z).some_mem]
        · have hz' : (P.makeSetAbsorbing I).isProb z = false := by simp [hzI, hz]
          simpa [hzI] using σ'.choose_mem z hz'
      choose_prob := fun z hz ↦ by
        by_cases hzI : z ∈ I
        · simp [hzI, hz]
        · have hz' : (P.makeSetAbsorbing I).isProb z = true := by simp [hzI, hz]
          simpa [hzI] using σ'.choose_prob z hz' }
  rcases hC σ x with ⟨t, htT, hpath⟩
  induction hpath using Relation.ReflTransGen.head_induction_on with
  | refl => exact reachesSet_of_mem (Or.inl htT)
  | @head a b hab _ ih =>
    by_cases haI : a ∈ I
    · exact reachesSet_of_mem (Or.inr haI)
    · refine reachesSet_of_step ?_ ih
      have hrow : (P.makeSetAbsorbing I).inducedChain σ' a = P.inducedChain σ a := by
        cases hpa : P.isProb a <;> simp [haI, hpa, σ]
      rwa [hrow]

end InitialVectorsAndReductions

end Papers.arxiv_2505_06769
