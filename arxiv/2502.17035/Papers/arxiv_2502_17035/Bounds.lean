module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karine Altisen, Marius Bozga, "Revisited
   Convergence of Dolev et al BFS Spanning Tree Algorithm", arXiv:2502.17035,
   https://arxiv.org/abs/2502.17035. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Fintype.Basic
public import Papers.arxiv_2502_17035.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.Lattice.Nat

/-!
# Bounds on Distance Values Along `d`-Steps

This module formalizes Section 5.1 (`sec:dstep-potential:bounds`, `main.tex:760-835`) and
Proposition 2(a) (`main.tex:1038-1059`) of Karine Altisen and Marius Bozga, *Revisited Convergence
of Dolev et al.'s BFS Spanning Tree Algorithm* (`arXiv:2502.17035`).

## Main definitions

- `maxD`, `minD`, `sumD`: maximum, minimum, and sum of `d`-values across all nodes.
- `dLe`: pointwise `d`-value preorder `γ₁ ≤_d γ₂`.
- `dbot`: bottom configuration `γ^⊥` with constant `d`-value `minD γ`.
- `dtopD`, `dtop`: top configuration `γ^⊤` defined recursively by graph distance to `r`.
- `boundSet`: invariant bounding set `B(γ₀) = { γ | γ₀^⊥ ≤_d γ ≤_d γ₀^⊤ }`.

## Main results

- `dbot_dLe`, `dLe_dtop`, `dbot_idem`, `dtop_idem`: Lemma 3(i) (`lemma:bounds:basic`).
- `dbot_mono`, `dtop_mono`: Lemma 3(ii) (`lemma:bounds:basic`).
- `dbot_dLe_of_dStep`, `dtop_dLe_of_dStep`: Lemma 4(i) (`lemma:bounds:dstep`).
- `bounds_of_dStep_reflTransGen`: Lemma 4(ii) (`lemma:bounds:dstep`).
- `mem_boundSet_self`, `preserves_boundSet`: Proposition 2(a) (`prop:dstep-potential`).
-/

public section

namespace Papers.arxiv_2502_17035

section Aggregates

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {r : V}

/-- Maximum `d`-value across all nodes in configuration `γ` (`max_d γ`, `main.tex:763-764`). -/
public def maxD (γ : Config G r) : ℕ :=
  Finset.univ.sup' ⟨r, Finset.mem_univ r⟩ γ.d

/-- Minimum `d`-value across all nodes in configuration `γ` (`min_d γ`, `main.tex:764-765`). -/
public def minD (γ : Config G r) : ℕ :=
  Finset.univ.inf' ⟨r, Finset.mem_univ r⟩ γ.d

/-- Sum of `d`-values across all nodes in configuration `γ` (`sum_d γ`, `main.tex:765-767`). -/
public def sumD (γ : Config G r) : ℕ :=
  ∑ q : V, γ.d q

/-- Every node's `d`-value is at most `maxD γ`. -/
public theorem le_maxD (γ : Config G r) (p : V) : γ.d p ≤ maxD γ :=
  Finset.le_sup' γ.d (Finset.mem_univ p)

/-- Some node attains `maxD γ`. -/
public theorem exists_d_eq_maxD (γ : Config G r) : ∃ p : V, γ.d p = maxD γ := by
  obtain ⟨p, _, hp⟩ := Finset.exists_mem_eq_sup' ⟨r, Finset.mem_univ r⟩ γ.d
  exact ⟨p, hp.symm⟩

/-- Upper-bound characterization of `maxD γ`. -/
public theorem maxD_le_iff {γ : Config G r} {m : ℕ} : maxD γ ≤ m ↔ ∀ p : V, γ.d p ≤ m :=
  ⟨fun h p ↦ le_trans (le_maxD γ p) h, fun h ↦ Finset.sup'_le _ _ fun p _ ↦ h p⟩

/-- `minD γ` is at most every node's `d`-value. -/
public theorem minD_le (γ : Config G r) (p : V) : minD γ ≤ γ.d p :=
  Finset.inf'_le γ.d (Finset.mem_univ p)

/-- Some node attains `minD γ`. -/
public theorem exists_d_eq_minD (γ : Config G r) : ∃ p : V, γ.d p = minD γ := by
  obtain ⟨p, _, hp⟩ := Finset.exists_mem_eq_inf' ⟨r, Finset.mem_univ r⟩ γ.d
  exact ⟨p, hp.symm⟩

/-- Lower-bound characterization of `minD γ`. -/
public theorem le_minD_iff {γ : Config G r} {m : ℕ} : m ≤ minD γ ↔ ∀ p : V, m ≤ γ.d p :=
  ⟨fun h p ↦ le_trans h (minD_le γ p), fun h ↦ Finset.le_inf' _ _ fun p _ ↦ h p⟩

/-- `minD γ ≤ maxD γ`. -/
public theorem minD_le_maxD (γ : Config G r) : minD γ ≤ maxD γ :=
  le_trans (minD_le γ r) (le_maxD γ r)

/-- `sumD` depends only on `d`-values. -/
public theorem sumD_eq_of_d_eq {γ₁ γ₂ : Config G r} (h : γ₁.d = γ₂.d) : sumD γ₁ = sumD γ₂ := by
  simp only [sumD, h]

end Aggregates

section PreorderAndBounds

variable {V : Type*} {G : SimpleGraph V} {r : V}

/-- Pointwise order `γ₁ ≤_d γ₂` on configurations comparing `d`-values (`main.tex:792-793`). -/
public def dLe (γ₁ γ₂ : Config G r) : Prop :=
  ∀ q : V, γ₁.d q ≤ γ₂.d q

/-- Pointwise characterization of `dLe`. -/
public theorem dLe_iff {γ₁ γ₂ : Config G r} : dLe γ₁ γ₂ ↔ ∀ q : V, γ₁.d q ≤ γ₂.d q :=
  Iff.rfl

/-- Reflexivity of `dLe`. -/
public theorem dLe_refl (γ : Config G r) : dLe γ γ :=
  fun _ ↦ le_rfl

/-- Transitivity of `dLe`. -/
public theorem dLe_trans {γ₁ γ₂ γ₃ : Config G r} (h₁ : dLe γ₁ γ₂) (h₂ : dLe γ₂ γ₃) :
    dLe γ₁ γ₃ :=
  fun q ↦ le_trans (h₁ q) (h₂ q)

/-- Configurations with identical `d`-values satisfy `dLe`. -/
public theorem dLe_of_d_eq {γ₁ γ₂ : Config G r} (h : γ₁.d = γ₂.d) : dLe γ₁ γ₂ :=
  fun _ ↦ h ▸ le_rfl

/-- Monotonicity of `sumD` with respect to `dLe`. -/
public theorem sumD_mono [Fintype V] {γ₁ γ₂ : Config G r} (h : dLe γ₁ γ₂) :
    sumD γ₁ ≤ sumD γ₂ :=
  Finset.sum_le_sum fun q _ ↦ h q

/-- Strict monotonicity of `sumD` when `γ₁ ≤_d γ₂` and at least one node strictly increases. -/
public theorem sumD_lt_sumD [Fintype V] {γ₁ γ₂ : Config G r} (hle : dLe γ₁ γ₂)
    (hlt : ∃ p : V, γ₁.d p < γ₂.d p) :
    sumD γ₁ < sumD γ₂ := by
  obtain ⟨p, hp⟩ := hlt
  exact Finset.sum_lt_sum (fun q _ ↦ hle q) ⟨p, Finset.mem_univ p, hp⟩

/-- Monotonicity of `minD` with respect to `dLe`. -/
public theorem minD_mono [Fintype V] {γ₁ γ₂ : Config G r} (h : dLe γ₁ γ₂) :
    minD γ₁ ≤ minD γ₂ :=
  le_minD_iff.mpr fun p ↦ le_trans (minD_le γ₁ p) (h p)

/-- Monotonicity of `maxD` with respect to `dLe`. -/
public theorem maxD_mono [Fintype V] {γ₁ γ₂ : Config G r} (h : dLe γ₁ γ₂) :
    maxD γ₁ ≤ maxD γ₂ :=
  maxD_le_iff.mpr fun p ↦ le_trans (h p) (le_maxD γ₂ p)

/-- Bottom configuration `γ^⊥` (`main.tex:767-772`): identical to `γ` except every node's
`d`-value is set to `minD γ`. -/
public def dbot [Fintype V] (γ : Config G r) : Config G r :=
  { γ with d := fun _ ↦ minD γ }

/-- The `d`-value of `dbot γ` at any node is `minD γ`. -/
@[simp]
public theorem dbot_d [Fintype V] (γ : Config G r) (p : V) : (dbot γ).d p = minD γ := by
  rfl

/-- `dbot γ` preserves parent pointers. -/
@[simp]
public theorem dbot_par [Fintype V] (γ : Config G r) : (dbot γ).par = γ.par := by
  rfl

/-- `minD (dbot γ) = minD γ`. -/
@[simp]
public theorem minD_dbot [Fintype V] (γ : Config G r) : minD (dbot γ) = minD γ :=
  le_antisymm (minD_le (dbot γ) r) (le_minD_iff.mpr fun _ ↦ le_rfl)

/-- In a connected graph `G`, every non-root node `p ≠ r` has a neighbor `q` strictly closer to
`r` with `G.dist p r = 1 + G.dist q r`. -/
public theorem exists_adj_dist_succ (hconn : G.Connected) {p : V} (hp : p ≠ r) :
    ∃ q : V, G.Adj p q ∧ G.dist p r = 1 + G.dist q r := by
  obtain ⟨w, hw⟩ := hconn.exists_walk_length_eq_dist p r
  cases w with
  | nil => exact absurd rfl hp
  | cons hadj w' =>
    rename_i q
    have h1 : G.dist q r ≤ w'.length := G.dist_le w'
    have h2 : G.dist p r ≤ G.dist p q + G.dist q r := hconn.dist_triangle
    have h3 : G.dist p q = 1 := G.dist_eq_one_iff_adj.mpr hadj
    simp only [SimpleGraph.Walk.length_cons] at hw
    exact ⟨q, hadj, by omega⟩

/-- Recursive distance component of the top configuration `γ^⊤` (`main.tex:773-780`), defined by
well-founded recursion on `G.dist p r`. -/
public noncomputable def dtopD (G : SimpleGraph V) (r : V) (d : V → ℕ) (p : V) : ℕ :=
  @dite ℕ (p = r) (Classical.propDecidable _)
    (fun _ ↦ d r)
    (fun _ ↦ max (d p) (1 + sInf { m : ℕ | ∃ (q : V)
      (_ : G.Adj p q ∧ G.dist p r = 1 + G.dist q r), m = dtopD G r d q }))
termination_by G.dist p r
decreasing_by
  rename_i h
  omega

/-- At the root `r`, `dtopD G r d r = d r`. -/
@[simp]
public theorem dtopD_root (G : SimpleGraph V) (r : V) (d : V → ℕ) : dtopD G r d r = d r := by
  rw [dtopD]
  simp

/-- Recursive equation for `dtopD` at a non-root node `p ≠ r`. -/
public theorem dtopD_of_ne (G : SimpleGraph V) (r : V) (d : V → ℕ) {p : V} (hp : p ≠ r) :
    dtopD G r d p =
      max (d p) (1 + sInf { m : ℕ | ∃ q : V, G.Adj p q ∧ G.dist p r = 1 + G.dist q r ∧
        m = dtopD G r d q }) := by
  conv_lhs => rw [dtopD]
  simp only [hp, ↓reduceDIte]
  have hset :
      { m : ℕ | ∃ (q : V) (_ : G.Adj p q ∧ G.dist p r = 1 + G.dist q r), m = dtopD G r d q } =
      { m : ℕ | ∃ q : V, G.Adj p q ∧ G.dist p r = 1 + G.dist q r ∧ m = dtopD G r d q } := by
    ext m
    simp only [Set.mem_ofPred_eq, exists_prop, and_assoc]
  rw [hset]

/-- Every node satisfies `d p ≤ dtopD G r d p`. -/
public theorem le_dtopD (G : SimpleGraph V) (r : V) (d : V → ℕ) (p : V) :
    d p ≤ dtopD G r d p := by
  by_cases hp : p = r
  · rw [hp, dtopD_root]
  · rw [dtopD_of_ne G r d hp]
    exact le_max_left _ _

/-- In a connected graph, for every non-root node `p ≠ r`, the inner minimum in `dtopD G r d p` is
attained by some closer neighbor `q`. -/
public theorem exists_adj_dtopD_eq (hconn : G.Connected) (r : V) (d : V → ℕ) {p : V} (hp : p ≠ r) :
    ∃ q : V, G.Adj p q ∧ G.dist p r = 1 + G.dist q r ∧
      dtopD G r d p = max (d p) (1 + dtopD G r d q) ∧
      ∀ q' : V, G.Adj p q' → G.dist p r = 1 + G.dist q' r →
        dtopD G r d q ≤ dtopD G r d q' := by
  obtain ⟨q₀, hq₀_adj, hq₀_dist⟩ := exists_adj_dist_succ hconn hp
  set S : Set ℕ := { m : ℕ | ∃ q : V, G.Adj p q ∧ G.dist p r = 1 + G.dist q r ∧
    m = dtopD G r d q }
  have hne : S.Nonempty := ⟨dtopD G r d q₀, q₀, hq₀_adj, hq₀_dist, rfl⟩
  obtain ⟨q, hadj, hdist, hmin⟩ := Nat.sInf_mem hne
  refine ⟨q, hadj, hdist, ?_, ?_⟩
  · rw [dtopD_of_ne G r d hp, hmin]
  · intro q' hadj' hdist'
    rw [← hmin]
    exact Nat.sInf_le ⟨q', hadj', hdist', rfl⟩

/-- Top configuration `γ^⊤` (`main.tex:767-780`): identical to `γ` except its `d`-values are given
by `dtopD G r γ.d`. -/
public noncomputable def dtop (γ : Config G r) : Config G r :=
  { γ with d := dtopD G r γ.d }

/-- The `d`-value of `dtop γ` at any node is `dtopD G r γ.d p`. -/
@[simp]
public theorem dtop_d (γ : Config G r) (p : V) : (dtop γ).d p = dtopD G r γ.d p := by
  rfl

/-- `dtop γ` preserves parent pointers. -/
@[simp]
public theorem dtop_par (γ : Config G r) : (dtop γ).par = γ.par := by
  rfl

/-! ### Lemma 3 (`lemma:bounds:basic`, `main.tex:801-814`) -/

/-- **Lemma 3(i)** (`lemma:bounds:basic`, first inequality): `γ^⊥ ≤_d γ`. -/
public theorem dbot_dLe [Fintype V] (γ : Config G r) : dLe (dbot γ) γ :=
  fun p ↦ minD_le γ p

/-- **Lemma 3(i)** (`lemma:bounds:basic`, second inequality): `γ ≤_d γ^⊤`. -/
public theorem dLe_dtop (γ : Config G r) : dLe γ (dtop γ) :=
  fun p ↦ le_dtopD G r γ.d p

/-- **Lemma 3(i)** (`lemma:bounds:basic`, idempotence of `dbot`): `(γ^⊥)^⊥ = γ^⊥`. -/
public theorem dbot_idem [Fintype V] (γ : Config G r) : dbot (dbot γ) = dbot γ := by
  ext p
  · simp
  · rfl

/-- Helper for idempotence of `dtopD`, proved by strong induction on `G.dist p r`. -/
private lemma dtopD_idem (r : V) (d : V → ℕ) (p : V) :
    dtopD G r (dtopD G r d) p = dtopD G r d p := by
  suffices ∀ n : ℕ, ∀ u : V, G.dist u r = n → dtopD G r (dtopD G r d) u = dtopD G r d u from
    this (G.dist p r) p rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro u hu
    by_cases hur : u = r
    · rw [hur, dtopD_root, dtopD_root]
    · rw [dtopD_of_ne G r (dtopD G r d) hur]
      have hset :
          { m : ℕ | ∃ q : V, G.Adj u q ∧ G.dist u r = 1 + G.dist q r ∧
              m = dtopD G r (dtopD G r d) q } =
          { m : ℕ | ∃ q : V, G.Adj u q ∧ G.dist u r = 1 + G.dist q r ∧
              m = dtopD G r d q } := by
        ext m
        simp only [Set.mem_ofPred_eq]
        constructor <;> rintro ⟨q, hadj, hdist, rfl⟩
        · exact ⟨q, hadj, hdist, ih (G.dist q r) (by omega) q rfl⟩
        · exact ⟨q, hadj, hdist, (ih (G.dist q r) (by omega) q rfl).symm⟩
      rw [hset]
      conv_lhs => rw [dtopD_of_ne G r d hur]
      conv_rhs => rw [dtopD_of_ne G r d hur]
      exact max_eq_left (le_max_right _ _)

/-- **Lemma 3(i)** (`lemma:bounds:basic`, idempotence of `dtop`): `(γ^⊤)^⊤ = γ^⊤`. -/
public theorem dtop_idem (γ : Config G r) : dtop (dtop γ) = dtop γ := by
  ext p
  · exact dtopD_idem r γ.d p
  · rfl

/-- **Lemma 3(ii)** (`lemma:bounds:basic`, monotonicity of `dbot`):
`γ₁ ≤_d γ₂ → γ₁^⊥ ≤_d γ₂^⊥`. -/
public theorem dbot_mono [Fintype V] {γ₁ γ₂ : Config G r} (h : dLe γ₁ γ₂) :
    dLe (dbot γ₁) (dbot γ₂) :=
  fun _ ↦ minD_mono h

/-- Helper for monotonicity of `dtopD`, proved by strong induction on `G.dist p r`. -/
private lemma dtopD_mono (hconn : G.Connected) (r : V) {d₁ d₂ : V → ℕ} (h : ∀ q, d₁ q ≤ d₂ q)
    (p : V) :
    dtopD G r d₁ p ≤ dtopD G r d₂ p := by
  suffices ∀ n : ℕ, ∀ u : V, G.dist u r = n → dtopD G r d₁ u ≤ dtopD G r d₂ u from
    this (G.dist p r) p rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro u hu
    by_cases hur : u = r
    · rw [hur, dtopD_root, dtopD_root]
      exact h r
    · obtain ⟨q₂, hadj₂, hdist₂, heq₂, _⟩ := exists_adj_dtopD_eq hconn r d₂ hur
      obtain ⟨q₁, _, _, heq₁, hmin₁⟩ := exists_adj_dtopD_eq hconn r d₁ hur
      rw [heq₁, heq₂]
      have hq₁₂ : dtopD G r d₁ q₁ ≤ dtopD G r d₂ q₂ :=
        le_trans (hmin₁ q₂ hadj₂ hdist₂) (ih (G.dist q₂ r) (by omega) q₂ rfl)
      exact max_le_max (h u) (Nat.add_le_add_left hq₁₂ 1)

/-- **Lemma 3(ii)** (`lemma:bounds:basic`, monotonicity of `dtop`):
`γ₁ ≤_d γ₂ → γ₁^⊤ ≤_d γ₂^⊤`. -/
public theorem dtop_mono (hconn : G.Connected) {γ₁ γ₂ : Config G r} (h : dLe γ₁ γ₂) :
    dLe (dtop γ₁) (dtop γ₂) :=
  fun p ↦ dtopD_mono hconn r h p

/-! ### Lemma 4 (`lemma:bounds:dstep`, `main.tex:822-834`) -/

/-- **Lemma 4(i)** (`lemma:bounds:dstep`, bottom bound): `γ →_d γ' → γ^⊥ ≤_d (γ')^⊥`. -/
public theorem dbot_dLe_of_dStep [Fintype V] (hconn : G.Connected) {γ γ' : Config G r}
    (hstep : DStep G r γ γ') :
    dLe (dbot γ) (dbot γ') := by
  intro _
  simp only [dbot_d]
  refine le_minD_iff.mpr fun p ↦ ?_
  by_cases hchg : γ'.d p = γ.d p
  · rw [hchg]
    exact minD_le γ p
  · obtain ⟨hp, hd'⟩ := dStep_ne_root_of_d_ne hstep hchg
    obtain ⟨q, _, hq⟩ := exists_adj_minNeighborDist_eq hconn γ.d hp
    rw [hd', hq]
    exact le_trans (minD_le γ q) (Nat.le_succ _)

/-- **Lemma 4(i)** (`lemma:bounds:dstep`, top bound): `γ →_d γ' → (γ')^⊤ ≤_d γ^⊤`. -/
public theorem dtop_dLe_of_dStep (hconn : G.Connected) {γ γ' : Config G r}
    (hstep : DStep G r γ γ') :
    dLe (dtop γ') (dtop γ) := by
  suffices ∀ n : ℕ, ∀ u : V, G.dist u r = n → dtopD G r γ'.d u ≤ dtopD G r γ.d u from
    fun p ↦ this (G.dist p r) p rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro u hu
    by_cases hur : u = r
    · rw [hur, dtopD_root, dtopD_root]
      exact le_of_eq (dStep_root_d_eq hstep).symm
    · obtain ⟨q', _, _, heq', hmin'⟩ := exists_adj_dtopD_eq hconn r γ'.d hur
      obtain ⟨q, hadj, hdist, heq, _⟩ := exists_adj_dtopD_eq hconn r γ.d hur
      rw [heq', heq]
      refine max_le ?_ ?_
      · by_cases hchg : γ'.d u = γ.d u
        · rw [hchg]
          exact le_max_left _ _
        · obtain ⟨_, hd'⟩ := dStep_ne_root_of_d_ne hstep hchg
          rw [hd']
          have h1 : minNeighborDist G γ.d u ≤ γ.d q + 1 := minNeighborDist_le hadj
          have h2 : γ.d q ≤ dtopD G r γ.d q := le_dtopD G r γ.d q
          exact le_trans (by omega : minNeighborDist G γ.d u ≤ 1 + dtopD G r γ.d q)
            (le_max_right _ _)
      · have hq'q : dtopD G r γ'.d q' ≤ dtopD G r γ.d q :=
          le_trans (hmin' q hadj hdist) (ih (G.dist q r) (by omega) q rfl)
        exact le_trans (Nat.add_le_add_left hq'q 1) (le_max_right _ _)

/-- **Lemma 4(ii)** (`lemma:bounds:dstep`): any configuration `γ` reachable from `γ₀` by a finite
sequence of `d`-steps satisfies `γ₀^⊥ ≤_d γ ≤_d γ₀^⊤`. -/
public theorem bounds_of_dStep_reflTransGen [Fintype V] (hconn : G.Connected)
    {γ₀ γ : Config G r} (hreach : Relation.ReflTransGen (DStep G r) γ₀ γ) :
    dLe (dbot γ₀) γ ∧ dLe γ (dtop γ₀) := by
  have hbot_top : dLe (dbot γ₀) (dbot γ) ∧ dLe (dtop γ) (dtop γ₀) := by
    induction hreach with
    | refl => exact ⟨dLe_refl _, dLe_refl _⟩
    | tail _ hstep ih =>
      exact ⟨dLe_trans ih.1 (dbot_dLe_of_dStep hconn hstep),
        dLe_trans (dtop_dLe_of_dStep hconn hstep) ih.2⟩
  exact ⟨dLe_trans hbot_top.1 (dbot_dLe γ), dLe_trans (dLe_dtop γ) hbot_top.2⟩

/-! ### Invariant Bounding Set `B(γ₀)` (Proposition 2(a)) -/

/-- The invariant bounding set `B(γ₀) = { γ | γ₀^⊥ ≤_d γ ∧ γ ≤_d γ₀^⊤ }` from Proposition 2(a)
(`main.tex:646-647`, `main.tex:1038-1059`). -/
public def boundSet [Fintype V] (γ₀ : Config G r) : Set (Config G r) :=
  { γ | dLe (dbot γ₀) γ ∧ dLe γ (dtop γ₀) }

/-- **Proposition 2(a)** (membership): `γ₀ ∈ B(γ₀)`. -/
public theorem mem_boundSet_self [Fintype V] (γ₀ : Config G r) : γ₀ ∈ boundSet γ₀ :=
  ⟨dbot_dLe γ₀, dLe_dtop γ₀⟩

/-- **Proposition 2(a)** (closure): `B(γ₀)` is closed under `d`-steps and `par`-steps. -/
public theorem preserves_boundSet [Fintype V] (hconn : G.Connected) (γ₀ : Config G r) :
    Relation.Preserves (DStep G r ⊔ PStep G r) (· ∈ boundSet γ₀) := by
  intro γ γ' hstep hγ
  rcases hstep with hdstep | hpstep
  · have hbot : dLe (dbot γ₀) γ' := by
      have h1 : dLe (dbot γ₀) (dbot γ) := by
        simpa only [dbot_idem] using dbot_mono hγ.1
      exact dLe_trans (dLe_trans h1 (dbot_dLe_of_dStep hconn hdstep)) (dbot_dLe γ')
    have htop : dLe γ' (dtop γ₀) := by
      have h1 : dLe (dtop γ) (dtop γ₀) := by
        simpa only [dtop_idem] using dtop_mono hconn hγ.2
      exact dLe_trans (dLe_trans (dLe_dtop γ') (dtop_dLe_of_dStep hconn hdstep)) h1
    exact ⟨hbot, htop⟩
  · have heq : γ.d = γ'.d := pStep_d_fun_eq hpstep
    exact ⟨dLe_trans hγ.1 (dLe_of_d_eq heq), dLe_trans (dLe_of_d_eq heq.symm) hγ.2⟩

/-- Every configuration `γ ∈ B(γ₀)` has all `d`-values bounded between `minD (dbot γ₀)` and
`maxD (dtop γ₀)`. -/
public theorem d_mem_Icc_of_mem_boundSet [Fintype V] {γ₀ γ : Config G r} (hγ : γ ∈ boundSet γ₀)
    (p : V) :
    minD (dbot γ₀) ≤ γ.d p ∧ γ.d p ≤ maxD (dtop γ₀) := by
  refine ⟨?_, le_trans (hγ.2 p) (le_maxD (dtop γ₀) p)⟩
  simpa only [minD_dbot, dbot_d] using hγ.1 p

/-- Every configuration `γ ∈ B(γ₀)` has `sumD γ` bounded between `sumD (dbot γ₀)` and
`sumD (dtop γ₀)`. -/
public theorem sumD_mem_Icc_of_mem_boundSet [Fintype V] {γ₀ γ : Config G r}
    (hγ : γ ∈ boundSet γ₀) :
    sumD (dbot γ₀) ≤ sumD γ ∧ sumD γ ≤ sumD (dtop γ₀) :=
  ⟨sumD_mono hγ.1, sumD_mono hγ.2⟩

end PreorderAndBounds

end Papers.arxiv_2502_17035
