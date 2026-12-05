module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gary Greaves, Huu An Phan, "Characteristic
   polynomials of $\{\pm 1\}$-matrices modulo a power of $2$", arXiv:2511.08333 (v1),
   https://arxiv.org/abs/2511.08333. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_08333.Basic
public import Papers.arxiv_2511_08333.GraphWalks

import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Nat.Choose.Basic

/-!
# Path-Graph Walk Identities and Boundary Counterexamples

Leaf and $c$-central vertex characterizations on path graphs $P_n$ together with exact open and
closed walk identities for Proposition 4.5 (`\label{pro:free_walk_of_path_graph}`), Proposition 4.6
(`\label{pro:walk_of_odd_path_graph}`), and Proposition 4.7 (`\label{pro:walk_of_even_path_graph}`)
of `arXiv:2511.08333v1`, including the sharp repair and counterexample for Proposition 4.7(ii),
under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2511.08333».isPathLeaf_iff_val`, `Papers.«arxiv-2511.08333».pathGraph_dist`,
  `Papers.«arxiv-2511.08333».isCCentral_iff_min_eq`: leaf and distance characterization of
  $c$-central vertices on $P_n$.
- `Papers.«arxiv-2511.08333».free_walk_of_path_graph_open`,
  `Papers.«arxiv-2511.08333».free_walk_of_path_graph_closed`: free open and closed walks on $P_n$
  (`\label{pro:free_walk_of_path_graph}`).
- `Papers.«arxiv-2511.08333».walk_of_odd_path_graph_i_open`,
  `Papers.«arxiv-2511.08333».walk_of_odd_path_graph_i_closed`,
  `Papers.«arxiv-2511.08333».walk_of_odd_path_graph_ii`,
  `Papers.«arxiv-2511.08333».walk_of_odd_path_graph_iii`,
  `Papers.«arxiv-2511.08333».walk_of_odd_path_graph_iv`: walk comparisons between $P_{2n-1}$ and
  $P_{2n-1+2^m}$ (`\label{pro:walk_of_odd_path_graph}`).
- `Papers.«arxiv-2511.08333».walk_of_even_path_graph_i`,
  `Papers.«arxiv-2511.08333».walk_of_even_path_graph_ii`,
  `Papers.«arxiv-2511.08333».walk_of_even_path_graph_iii`,
  `Papers.«arxiv-2511.08333».walk_of_even_path_graph_ii_counterexample`: walk comparisons between
  $P_{2n}$ and $P_{2n+2^m}$ (`\label{pro:walk_of_even_path_graph}`), together with the sharp
  repair and counterexample for Proposition 4.7(ii).

## Source correspondence

- `paper.tex` (`arXiv:2511.08333v1`):
  - Section 4 (`paper.tex:638-647`): `isPathLeaf_iff_val`, `pathGraph_dist`,
    `isCCentral_iff_min_eq`.
  - Section 4 (`paper.tex:651-750`, `\label{pro:free_walk_of_path_graph}`,
    `\label{pro:walk_of_odd_path_graph}`, `\label{pro:walk_of_even_path_graph}`): path walk
    identities and repaired Proposition 4.7(ii).

## Formalization notes

Proposition 4.7(ii) (`paper.tex:740-743`) omits the exclusion $(c, k) = (n - 1, n + 1)$, which is
false at $n = 2, m = 1, c = 1, k = 3$ (`walk_of_even_path_graph_ii_counterexample`). The repaired
theorem `walk_of_even_path_graph_ii` adds the sharp hypothesis `¬ (c = n - 1 ∧ k = n + 1)`.
-/

public section

namespace Papers.arxiv_2511_08333

open Matrix Finset BigOperators

/-! ### Path graph leaves, distances, and $c$-central characterization -/

/-- A vertex of $P_n$ ($n \ge 2$) is a leaf (`degree = 1`) iff it is an endpoint `0` or
`n - 1`. -/
theorem isPathLeaf_iff_val {n : ℕ} (hn : 2 ≤ n) (v : Fin n) :
    IsPathLeaf v ↔ (v : ℕ) = 0 ∨ (v : ℕ) = n - 1 := by
  classical
  rw [isPathLeaf_iff, SimpleGraph.degree_eq_one_iff_existsUnique_adj]
  constructor
  · rintro ⟨w, _, huniq⟩
    by_contra hnot; push Not at hnot
    have hu₁ : (SimpleGraph.pathGraph n).Adj v ⟨(v : ℕ) - 1, by omega⟩ := by
      rw [SimpleGraph.pathGraph_adj]; right; dsimp; omega
    have hu₂ : (SimpleGraph.pathGraph n).Adj v ⟨(v : ℕ) + 1, by omega⟩ := by
      rw [SimpleGraph.pathGraph_adj]; left; rfl
    have hval := congrArg Fin.val ((huniq _ hu₁).trans (huniq _ hu₂).symm)
    dsimp at hval; omega
  · rintro (hv0 | hvn)
    · refine ⟨⟨1, by omega⟩, (SimpleGraph.pathGraph_adj).mpr (Or.inl (by simp [hv0])),
        fun u hu ↦ Fin.ext ?_⟩
      dsimp only at hu; rw [SimpleGraph.pathGraph_adj] at hu; dsimp; omega
    · refine ⟨⟨n - 2, by omega⟩, (SimpleGraph.pathGraph_adj).mpr (Or.inr (by dsimp; omega)),
        fun u hu ↦ Fin.ext ?_⟩
      dsimp only at hu; rw [SimpleGraph.pathGraph_adj] at hu; dsimp; omega

private theorem pathGraph_walk_abs_le_length {n : ℕ} {u v : Fin n}
    (p : (SimpleGraph.pathGraph n).Walk u v) :
    Int.natAbs ((u : ℤ) - (v : ℤ)) ≤ p.length := by
  induction p with
  | nil => simp
  | @cons a b c hadj p ih =>
      rw [SimpleGraph.pathGraph_adj] at hadj; rw [SimpleGraph.Walk.length_cons]; omega

private def pathGraphMonotoneWalk {n : ℕ} :
    ∀ (d : ℕ) (a b : Fin n), (b : ℕ) = (a : ℕ) + d →
      { p : (SimpleGraph.pathGraph n).Walk a b // p.length = d }
  | 0, a, b, h => ⟨SimpleGraph.Walk.nil.copy rfl (Fin.ext (by omega)), by simp⟩
  | d + 1, a, b, h =>
      let a' : Fin n := ⟨(a : ℕ) + 1, by omega⟩
      have hsub := pathGraphMonotoneWalk d a' b (by dsimp [a']; omega)
      ⟨SimpleGraph.Walk.cons ((SimpleGraph.pathGraph_adj).mpr (Or.inl rfl)) hsub.1,
        by simp [hsub.2]⟩

/-- Graph distance in $P_n$ equals $\lvert u - v \rvert$. -/
theorem pathGraph_dist {n : ℕ} (u v : Fin n) :
    (SimpleGraph.pathGraph n).dist u v = Int.natAbs ((u : ℤ) - (v : ℤ)) := by
  have hle : Int.natAbs ((u : ℤ) - (v : ℤ)) ≤ (SimpleGraph.pathGraph n).dist u v := by
    rcases (SimpleGraph.preconnected_pathGraph n u v).exists_walk_length_eq_dist with ⟨p, hp⟩
    exact hp ▸ pathGraph_walk_abs_le_length p
  have hge : (SimpleGraph.pathGraph n).dist u v ≤ Int.natAbs ((u : ℤ) - (v : ℤ)) := by
    rcases le_total (u : ℕ) (v : ℕ) with huv | hvu
    · obtain ⟨p, hp⟩ := pathGraphMonotoneWalk ((v : ℕ) - (u : ℕ)) u v (by omega)
      exact (SimpleGraph.dist_le p).trans (by omega)
    · obtain ⟨p, hp⟩ := pathGraphMonotoneWalk ((u : ℕ) - (v : ℕ)) v u (by omega)
      exact (SimpleGraph.dist_le p.reverse).trans (by rw [p.length_reverse]; omega)
  exact le_antisymm hge hle

/-- In $P_n$ ($n \ge 2$), $v$ is $c$-central iff $\min(v, n - 1 - v) = c$. -/
theorem isCCentral_iff_min_eq {n : ℕ} (hn : 2 ≤ n) (c : ℕ) (v : Fin n) :
    IsCCentral c v ↔ min (v : ℕ) (n - 1 - (v : ℕ)) = c := by
  rw [isCCentral_def]
  have h0_leaf : IsPathLeaf (⟨0, by omega⟩ : Fin n) := (isPathLeaf_iff_val hn _).mpr (Or.inl rfl)
  have hn_leaf : IsPathLeaf (⟨n - 1, by omega⟩ : Fin n) :=
    (isPathLeaf_iff_val hn _).mpr (Or.inr rfl)
  have hd0 : (SimpleGraph.pathGraph n).dist v ⟨0, by omega⟩ = (v : ℕ) := by
    rw [pathGraph_dist]; simp
  have hdn : (SimpleGraph.pathGraph n).dist v ⟨n - 1, by omega⟩ = n - 1 - (v : ℕ) := by
    rw [pathGraph_dist]; dsimp; omega
  constructor
  · rintro ⟨⟨u, hu, hdu⟩, hmin⟩
    have hle0 : c ≤ (v : ℕ) := hd0 ▸ hmin _ h0_leaf
    have hlen : c ≤ n - 1 - (v : ℕ) := hdn ▸ hmin _ hn_leaf
    rcases (isPathLeaf_iff_val hn u).mp hu with hu0 | hun
    · rw [show u = ⟨0, by omega⟩ from Fin.ext hu0, hd0] at hdu; omega
    · rw [show u = ⟨n - 1, by omega⟩ from Fin.ext hun, hdn] at hdu; omega
  · intro hc
    refine ⟨?_, fun u hu ↦ ?_⟩
    · rcases le_total (v : ℕ) (n - 1 - (v : ℕ)) with hle | hle
      · exact ⟨⟨0, by omega⟩, h0_leaf, by rw [hd0]; omega⟩
      · exact ⟨⟨n - 1, by omega⟩, hn_leaf, by rw [hdn]; omega⟩
    · rcases (isPathLeaf_iff_val hn u).mp hu with hu0 | hun
      · rw [show u = ⟨0, by omega⟩ from Fin.ext hu0, hd0]; omega
      · rw [show u = ⟨n - 1, by omega⟩ from Fin.ext hun, hdn]; omega

/-! ### Binary-step characterization of walks in $P_n$ -/

private def PathWalkValid {n k : ℕ} (v : Fin n) (b : Fin k → Bool) : Prop :=
  ∀ j : ℕ, j ≤ k → 0 ≤ prefixStepSum (v : ℤ) b j ∧ prefixStepSum (v : ℤ) b j < (n : ℤ)

private instance instDecidablePathWalkValid {n k : ℕ} (v : Fin n) :
    DecidablePred (PathWalkValid (k := k) v) := fun b ↦
  decidable_of_iff
    (∀ j : Fin (k + 1),
      0 ≤ prefixStepSum (v : ℤ) b j.1 ∧ prefixStepSum (v : ℤ) b j.1 < (n : ℤ))
    ⟨fun h j hj ↦ h ⟨j, Nat.lt_succ_of_le hj⟩, fun h j ↦ h j.1 (Nat.lt_succ_iff.mp j.2)⟩

private lemma pathWalk_getVert_eq {n k : ℕ} {v u : Fin n}
    (p : (SimpleGraph.pathGraph n).Walk v u) (hp : p.length = k) :
    let b : Fin k → Bool := fun i ↦ decide ((p.getVert (i.1 + 1) : ℕ) = (p.getVert i.1 : ℕ) + 1)
    ∀ j ≤ k, ((p.getVert j : ℕ) : ℤ) = prefixStepSum (v : ℤ) b j := by
  intro b j hj
  induction j with
  | zero => simp [p.getVert_zero, prefixStepSum_zero]
  | succ j ih =>
      have hjlt : j < k := by omega
      have hadj := (SimpleGraph.pathGraph_adj (n := n) (u := p.getVert j)
        (v := p.getVert (j + 1))).mp (p.adj_getVert_succ (by omega : j < p.length))
      have hsucc := prefixStepSum_succ (v : ℤ) b ⟨j, hjlt⟩
      change prefixStepSum (v : ℤ) b (j + 1) =
        prefixStepSum (v : ℤ) b j + (if b ⟨j, hjlt⟩ then 1 else -1) at hsucc
      rw [hsucc, ← ih (by omega)]
      rcases hadj with hinc | hdec
      · have hb1 : b ⟨j, hjlt⟩ = true := decide_eq_true hinc.symm
        rw [hb1]; clear hb1; simp only [↓reduceIte]; omega
      · have hb0 : b ⟨j, hjlt⟩ = false := decide_eq_false (by dsimp; omega)
        rw [hb0]; clear hb0; simp only [Bool.false_eq_true, ↓reduceIte]; omega

private noncomputable def pathWalkFromFinEquiv {n k : ℕ} (v : Fin n) :
    (Σ u : Fin n, { p : (SimpleGraph.pathGraph n).Walk v u // p.length = k }) ≃
      { b : Fin k → Bool // PathWalkValid v b } := by
  let toB : (Σ u : Fin n, { p : (SimpleGraph.pathGraph n).Walk v u // p.length = k }) →
      { b : Fin k → Bool // PathWalkValid v b } :=
    fun ⟨_, p, hp⟩ ↦
      ⟨fun i ↦ decide ((p.getVert (i.1 + 1) : ℕ) = (p.getVert i.1 : ℕ) + 1), fun j hj ↦ by
        rw [← pathWalk_getVert_eq p hp j hj]
        exact ⟨Nat.cast_nonneg _, Int.ofNat_lt.mpr (p.getVert j).isLt⟩⟩
  let vert : (Fin k → Bool) → ℕ → Fin n := fun b j ↦
    if h : 0 ≤ prefixStepSum (v : ℤ) b j ∧ prefixStepSum (v : ℤ) b j < (n : ℤ) then
      ⟨Int.toNat (prefixStepSum (v : ℤ) b j), by omega⟩
    else v
  have hver : ∀ (b : Fin k → Bool) (hb : PathWalkValid v b) (j : ℕ) (hj : j ≤ k),
      ((vert b j : ℕ) : ℤ) = prefixStepSum (v : ℤ) b j := fun b hb j hj ↦ by
    have hbj := hb j hj
    dsimp [vert]
    by_cases h : 0 ≤ prefixStepSum (v : ℤ) b j ∧ prefixStepSum (v : ℤ) b j < (n : ℤ)
    · simp [h]
    · exact absurd hbj h
  let invB : { b : Fin k → Bool // PathWalkValid v b } →
      (Σ u : Fin n, { p : (SimpleGraph.pathGraph n).Walk v u // p.length = k }) :=
    fun ⟨b, hb⟩ ↦
      have hadj : ∀ j < k, (SimpleGraph.pathGraph n).Adj (vert b j) (vert b (j + 1)) :=
        fun j hj ↦ by
          rw [SimpleGraph.pathGraph_adj]
          have h1 := hver b hb j (by omega); have h2 := hver b hb (j + 1) (by omega)
          have hs := prefixStepSum_succ (v : ℤ) b ⟨j, hj⟩
          cases hb' : b ⟨j, hj⟩ <;> simp only [hb', ↓reduceIte, Bool.false_eq_true] at hs <;> omega
      have hv0 : vert b 0 = v := Fin.ext (by
        have h1 := hver b hb 0 (Nat.zero_le k); rw [prefixStepSum_zero] at h1; omega)
      ⟨vert b k, (walkOfVerts (vert b) k hadj).copy hv0 rfl, by simp [length_walkOfVerts]⟩
  refine ⟨toB, invB, fun ⟨u, p, hp⟩ ↦ ?_, fun ⟨b, hb⟩ ↦ ?_⟩
  · dsimp [toB, invB]
    set b : Fin k → Bool := fun i ↦ decide ((p.getVert (i.1 + 1) : ℕ) = (p.getVert i.1 : ℕ) + 1)
    have hpos := pathWalk_getVert_eq p hp
    have hb : PathWalkValid v b := fun j hj ↦ by
      rw [← hpos j hj]; exact ⟨Nat.cast_nonneg _, Int.ofNat_lt.mpr (p.getVert j).isLt⟩
    have hu : vert b k = u := Fin.ext (by
      have h1 := hver b hb k (le_refl k)
      have h2 := hpos k (le_refl k)
      change ((p.getVert k : ℕ) : ℤ) = prefixStepSum (v : ℤ) b k at h2
      rw [show p.getVert k = u by rw [← hp, p.getVert_length]] at h2; omega)
    have hfin : ∀ {u' : Fin n} (hu' : u' = u) (q : (SimpleGraph.pathGraph n).Walk v u')
        (hq : q.length = k) (hqp : q.copy rfl hu' = p),
        (⟨u', ⟨q, hq⟩⟩ : Σ x : Fin n, { r : (SimpleGraph.pathGraph n).Walk v x // r.length = k }) =
          ⟨u, ⟨p, hp⟩⟩ := by
      intro _ hu' q _ hqp; subst hu' hqp; rfl
    refine hfin hu _ (by simp [length_walkOfVerts])
      (SimpleGraph.Walk.ext_getVert_le_length (by simp [length_walkOfVerts, hp]) fun j hj ↦ ?_)
    have hj' : j ≤ k := by simpa [length_walkOfVerts] using hj
    rw [SimpleGraph.Walk.getVert_copy, SimpleGraph.Walk.getVert_copy,
      getVert_walkOfVerts _ k _ j hj']
    exact Fin.ext ((Nat.cast_inj (R := ℤ)).mp (by
      have h1 := hver b hb j hj'; have h2 := hpos j hj'
      exact h1.trans h2.symm))
  · dsimp [invB, toB]; apply Subtype.ext; ext i
    change decide ((((walkOfVerts (vert b) k _).copy _ rfl).getVert (i.1 + 1) : ℕ) =
      (((walkOfVerts (vert b) k _).copy _ rfl).getVert i.1 : ℕ) + 1) = b i
    rw [SimpleGraph.Walk.getVert_copy, getVert_walkOfVerts _ k _ (i.1 + 1) (by omega),
      SimpleGraph.Walk.getVert_copy, getVert_walkOfVerts _ k _ i.1 (by omega)]
    have h1 := hver b hb i.1 (by omega); have h2 := hver b hb (i.1 + 1) (by omega)
    have hs := prefixStepSum_succ (v : ℤ) b i
    cases hbi : b i
    · simp only [hbi, ↓reduceIte, Bool.false_eq_true] at hs
      exact decide_eq_false (by omega)
    · simp only [hbi, ↓reduceIte] at hs
      exact decide_eq_true (by omega)

private noncomputable def pathClosedWalkFromEquiv {n k : ℕ} (v : Fin n) :
    { p : (SimpleGraph.pathGraph n).Walk v v // p.length = k } ≃
      { b : Fin k → Bool // PathWalkValid v b ∧
        (Finset.univ.filter fun i : Fin k ↦ b i).card * 2 = k } := by
  let toB : { p : (SimpleGraph.pathGraph n).Walk v v // p.length = k } →
      { b : Fin k → Bool // PathWalkValid v b ∧
        (Finset.univ.filter fun i : Fin k ↦ b i).card * 2 = k } :=
    fun ⟨p, hp⟩ ↦
      let res := pathWalkFromFinEquiv v ⟨v, ⟨p, hp⟩⟩
      have hpos : prefixStepSum (v : ℤ) res.1 k = (v : ℤ) := by
        have h0 := pathWalk_getVert_eq p hp k (le_refl k)
        rw [show p.getVert k = v by rw [← hp, p.getVert_length]] at h0
        exact h0.symm
      ⟨res.1, res.2, by rw [prefixStepSum_end_int] at hpos; omega⟩
  let invB : { b : Fin k → Bool // PathWalkValid v b ∧
        (Finset.univ.filter fun i : Fin k ↦ b i).card * 2 = k } →
      { p : (SimpleGraph.pathGraph n).Walk v v // p.length = k } :=
    fun ⟨b, hb, hcl⟩ ↦
      let s := (pathWalkFromFinEquiv v).symm ⟨b, hb⟩
      have hs1 : s.1 = v := Fin.ext ((Nat.cast_inj (R := ℤ)).mp <| by
        have h0 := pathWalk_getVert_eq s.2.1 s.2.2 k (le_refl k)
        have hsk : s.2.1.getVert k = s.1 := by
          have hl := s.2.1.getVert_length; rwa [s.2.2] at hl
        have hsb : (fun i : Fin k ↦
            decide ((s.2.1.getVert (i.1 + 1) : ℕ) = (s.2.1.getVert i.1 : ℕ) + 1)) = b :=
          congrArg Subtype.val ((pathWalkFromFinEquiv v).apply_symm_apply ⟨b, hb⟩)
        rw [hsk] at h0
        change ((s.1 : ℕ) : ℤ) = prefixStepSum (v : ℤ) _ k at h0
        rw [hsb, prefixStepSum_end_int] at h0; omega)
      ⟨s.2.1.copy rfl hs1, by simpa using s.2.2⟩
  refine ⟨toB, invB, fun ⟨p, hp⟩ ↦ ?_, fun ⟨b, hb, hcl⟩ ↦ ?_⟩
  · dsimp [toB, invB]; apply Subtype.ext
    have hL := (pathWalkFromFinEquiv v).left_inv ⟨v, ⟨p, hp⟩⟩
    have hfin : ∀ {u : Fin n} (hu : u = v) (q : (SimpleGraph.pathGraph n).Walk v u)
        (hq : q.length = k), (⟨u, ⟨q, hq⟩⟩ : Σ x : Fin n,
          { r : (SimpleGraph.pathGraph n).Walk v x // r.length = k }) = ⟨v, ⟨p, hp⟩⟩ →
        q.copy rfl hu = p := by
      intro _ hu q hq heq; subst hu
      exact congrArg Subtype.val (eq_of_heq (Sigma.ext_iff.mp heq).2)
    exact hfin _ _ _ hL
  · dsimp [invB, toB]; apply Subtype.ext; ext i
    have hR := congrArg Subtype.val ((pathWalkFromFinEquiv v).right_inv ⟨b, hb⟩)
    change decide (((((pathWalkFromFinEquiv v).symm ⟨b, hb⟩).2.1.copy rfl _).getVert (i.1 + 1) :
      ℕ) = ((((pathWalkFromFinEquiv v).symm ⟨b, hb⟩).2.1.copy rfl _).getVert i.1 : ℕ) + 1) = b i
    simp_rw [SimpleGraph.Walk.getVert_copy]
    exact congrFun hR i

private theorem pathGraph_mulVec_onesVec (n k : ℕ) (v : Fin n) :
    (((SimpleGraph.pathGraph n).toDigraph.adjMatrix ℤ ^ k) *ᵥ onesVec (Fin n)) v =
      (Fintype.card { b : Fin k → Bool // PathWalkValid v b } : ℤ) := by
  classical
  rw [mulVec_onesVec_eq_sum_card_walk, ← Nat.cast_sum, ← Fintype.card_sigma]
  exact congrArg Nat.cast (Fintype.card_congr (pathWalkFromFinEquiv v))

private theorem pathGraph_adjMatrix_pow_diag (n k : ℕ) (v : Fin n) :
    ((SimpleGraph.pathGraph n).toDigraph.adjMatrix ℤ ^ k) v v =
      (Fintype.card { b : Fin k → Bool // PathWalkValid v b ∧
        (Finset.univ.filter fun i : Fin k ↦ b i).card * 2 = k } : ℤ) := by
  classical
  rw [adjMatrix_pow_apply_card_walk]
  exact congrArg Nat.cast (Fintype.card_congr (pathClosedWalkFromEquiv v))

private lemma filter_not_bool_card_add {k : ℕ} (b : Fin k → Bool) :
    (Finset.univ.filter fun i : Fin k ↦ b i).card +
      (Finset.univ.filter fun i : Fin k ↦ !b i).card = k := by
  have hdisj : Disjoint (Finset.univ.filter fun i : Fin k ↦ b i)
      (Finset.univ.filter fun i : Fin k ↦ !b i) :=
    Finset.disjoint_left.mpr fun i h1 h2 ↦ by
      simp only [mem_filter] at h1 h2; simp [h1.2] at h2
  have hunion : (Finset.univ.filter fun i : Fin k ↦ b i) ∪
      (Finset.univ.filter fun i : Fin k ↦ !b i) = Finset.univ := by
    ext i; cases b i <;> simp
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_fin]

private lemma prefixStepSum_open_bound {k : ℕ} (b : Fin k → Bool) {j : ℕ} (hj : j ≤ k) :
    -(j : ℤ) ≤ prefixStepSum (0 : ℤ) b j ∧ prefixStepSum (0 : ℤ) b j ≤ (j : ℤ) := by
  induction j with
  | zero => simp [prefixStepSum_zero]
  | succ j ih =>
      have := ih (by omega)
      rw [prefixStepSum_succ _ b ⟨j, by omega⟩]
      cases b ⟨j, by omega⟩ <;> simp <;> omega

private lemma prefixStepSum_split_card {k : ℕ} (b : Fin k → Bool) (j : ℕ) :
    prefixStepSum (0 : ℤ) b j =
      ((Finset.univ.filter fun i : Fin k ↦ b i ∧ (i : ℕ) < j).card : ℤ) -
        ((Finset.univ.filter fun i : Fin k ↦ !b i ∧ (i : ℕ) < j).card : ℤ) := by
  rw [prefixStepSum_def, zero_add]
  have hsplit : ∀ i : Fin k,
      (if (i : ℕ) < j then (if b i then (1 : ℤ) else -1) else 0) =
        (if b i ∧ (i : ℕ) < j then (1 : ℤ) else 0) -
          (if !b i ∧ (i : ℕ) < j then (1 : ℤ) else 0) := fun i ↦ by
    by_cases hij : (i : ℕ) < j <;> cases b i <;> simp [hij]
  simp_rw [hsplit, sum_sub_distrib, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]

private lemma prefixStepSum_closed_bound {k : ℕ} {b : Fin k → Bool}
    (hcl : (Finset.univ.filter fun i : Fin k ↦ b i).card * 2 = k) {j : ℕ} (_hj : j ≤ k) :
    -((k / 2 : ℕ) : ℤ) ≤ prefixStepSum (0 : ℤ) b j ∧
      prefixStepSum (0 : ℤ) b j ≤ ((k / 2 : ℕ) : ℤ) := by
  have hsT : (Finset.univ.filter fun i : Fin k ↦ b i ∧ (i : ℕ) < j).card ≤ k / 2 := by
    have := Finset.card_le_card (show (Finset.univ.filter fun i : Fin k ↦ b i ∧ (i : ℕ) < j) ⊆
      Finset.univ.filter fun i : Fin k ↦ b i from fun i hi ↦ by
        simp only [mem_filter, mem_univ, true_and] at hi ⊢; exact hi.1)
    omega
  have hsF : (Finset.univ.filter fun i : Fin k ↦ !b i ∧ (i : ℕ) < j).card ≤ k / 2 := by
    have hsum := filter_not_bool_card_add b
    have := Finset.card_le_card (show (Finset.univ.filter fun i : Fin k ↦ !b i ∧ (i : ℕ) < j) ⊆
      Finset.univ.filter fun i : Fin k ↦ !b i from fun i hi ↦ by
        simp only [mem_filter, mem_univ, true_and] at hi ⊢; exact hi.1)
    omega
  rw [prefixStepSum_split_card]; omega

private lemma prefixStepSum_add_const {k : ℕ} (v : ℤ) (b : Fin k → Bool) (j : ℕ) :
    prefixStepSum v b j = v + prefixStepSum 0 b j := by
  rw [prefixStepSum_def, prefixStepSum_def]; ring

private lemma prefixStepSum_neg_steps {k : ℕ} (v : ℤ) (b : Fin k → Bool) (j : ℕ) :
    prefixStepSum v (fun i ↦ !b i) j = v - prefixStepSum 0 b j := by
  rw [prefixStepSum_def, prefixStepSum_def, zero_add, sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun i _ ↦ ?_
  by_cases hij : (i : ℕ) < j <;> cases b i <;> simp [hij]

private lemma pathWalkValid_mirror {n k : ℕ} (v v' : Fin n) (hvv : (v : ℕ) + (v' : ℕ) = n - 1)
    (b : Fin k → Bool) :
    PathWalkValid v b ↔ PathWalkValid v' (fun i ↦ !b i) := by
  have hn1 : 1 ≤ n := Nat.lt_of_le_of_lt (Nat.zero_le _) v.isLt
  have hpos : ∀ j, prefixStepSum (v' : ℤ) (fun i ↦ !b i) j =
      ((n : ℤ) - 1) - prefixStepSum (v : ℤ) b j := fun j ↦ by
    rw [prefixStepSum_neg_steps, prefixStepSum_add_const (v : ℤ)]; omega
  constructor <;> intro h j hj <;> have h0 := h j hj <;> rw [hpos j] at * <;> omega

private lemma pathWalk_open_mirror {n k : ℕ} (v v' : Fin n) (hvv : (v : ℕ) + (v' : ℕ) = n - 1) :
    (((SimpleGraph.pathGraph n).toDigraph.adjMatrix ℤ ^ k) *ᵥ onesVec (Fin n)) v =
      (((SimpleGraph.pathGraph n).toDigraph.adjMatrix ℤ ^ k) *ᵥ onesVec (Fin n)) v' := by
  classical
  rw [pathGraph_mulVec_onesVec, pathGraph_mulVec_onesVec]
  exact congrArg Nat.cast (Fintype.card_congr
    ⟨fun ⟨b, hb⟩ ↦ ⟨fun i ↦ !b i, (pathWalkValid_mirror v v' hvv b).mp hb⟩,
     fun ⟨b, hb⟩ ↦ ⟨fun i ↦ !b i, (pathWalkValid_mirror v' v (by omega) b).mp hb⟩,
     fun ⟨_, _⟩ ↦ by ext i; simp, fun ⟨_, _⟩ ↦ by ext i; simp⟩)

private lemma pathWalk_closed_mirror {n k : ℕ} (v v' : Fin n) (hvv : (v : ℕ) + (v' : ℕ) = n - 1) :
    ((SimpleGraph.pathGraph n).toDigraph.adjMatrix ℤ ^ k) v v =
      ((SimpleGraph.pathGraph n).toDigraph.adjMatrix ℤ ^ k) v' v' := by
  classical
  rw [pathGraph_adjMatrix_pow_diag, pathGraph_adjMatrix_pow_diag]
  have hcl : ∀ b : Fin k → Bool,
      (Finset.univ.filter fun i : Fin k ↦ b i).card * 2 = k →
      (Finset.univ.filter fun i : Fin k ↦ !b i).card * 2 = k :=
    fun b h ↦ by have := filter_not_bool_card_add b; omega
  exact congrArg Nat.cast (Fintype.card_congr
    ⟨fun ⟨b, hb, hc⟩ ↦ ⟨fun i ↦ !b i, (pathWalkValid_mirror v v' hvv b).mp hb, hcl b hc⟩,
     fun ⟨b, hb, hc⟩ ↦ ⟨fun i ↦ !b i, (pathWalkValid_mirror v' v (by omega) b).mp hb, hcl b hc⟩,
     fun ⟨_, _, _⟩ ↦ by ext i; simp, fun ⟨_, _, _⟩ ↦ by ext i; simp⟩)

/-! ### Proposition 4.5 (`pro:free_walk_of_path_graph`) -/

/-- Proposition 4.5(i) (`\label{pro:free_walk_of_path_graph}`, `paper.tex:651-677`): open $k$-walks
from a $c$-central vertex of $P_n$ when $k \le c$ equal $2^k$. -/
theorem free_walk_of_path_graph_open {n c k : ℕ} (hn : 2 ≤ n) {v : Fin n} (hv : IsCCentral c v)
    (hk : k ≤ c) :
    (((SimpleGraph.pathGraph n).toDigraph.adjMatrix ℤ ^ k) *ᵥ onesVec (Fin n)) v = (2 : ℤ) ^ k := by
  classical
  have hmin := (isCCentral_iff_min_eq hn c v).mp hv
  have hcv : c ≤ (v : ℕ) := hmin ▸ min_le_left _ _
  have hcnv : c ≤ n - 1 - (v : ℕ) := hmin ▸ min_le_right _ _
  rw [pathGraph_mulVec_onesVec]
  have hval : ∀ b : Fin k → Bool, PathWalkValid v b := fun b j hj ↦ by
    have hb := prefixStepSum_open_bound b hj
    rw [prefixStepSum_add_const]; omega
  rw [Fintype.card_congr (Equiv.subtypeUnivEquiv hval), Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin]
  norm_cast

/-- Proposition 4.5(ii) (`\label{pro:free_walk_of_path_graph}`, `paper.tex:651-677`): closed
$k$-walks from a $c$-central vertex of $P_n$ when $k \le 2c$. -/
theorem free_walk_of_path_graph_closed {n c k : ℕ} (hn : 2 ≤ n) {v : Fin n} (hv : IsCCentral c v)
    (hk : k ≤ 2 * c) :
    ((SimpleGraph.pathGraph n).toDigraph.adjMatrix ℤ ^ k) v v =
      if Odd k then 0 else (k.choose (k / 2) : ℤ) := by
  classical
  have hmin := (isCCentral_iff_min_eq hn c v).mp hv
  have hcv : c ≤ (v : ℕ) := hmin ▸ min_le_left _ _
  have hcnv : c ≤ n - 1 - (v : ℕ) := hmin ▸ min_le_right _ _
  rw [pathGraph_adjMatrix_pow_diag]
  by_cases hodd : Odd k
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hodd h]
    have hemp : IsEmpty { b : Fin k → Bool // PathWalkValid v b ∧
        (Finset.univ.filter fun i : Fin k ↦ b i).card * 2 = k } :=
      ⟨fun ⟨_, _, hcl⟩ ↦ by rcases hodd with ⟨m, hm⟩; omega⟩
    rw [@Fintype.card_eq_zero _ _ hemp]; rfl
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hodd]
    rcases Nat.not_odd_iff_even.mp hodd with ⟨m, hm⟩
    have hiff : ∀ b : Fin k → Bool,
        (PathWalkValid v b ∧ (Finset.univ.filter fun i : Fin k ↦ b i).card * 2 = k) ↔
          (Finset.univ.filter fun i : Fin k ↦ b i).card = k / 2 := fun b ↦
      ⟨fun ⟨_, hcl⟩ ↦ by omega, fun hb ↦ by
        have hcl : (Finset.univ.filter fun i : Fin k ↦ b i).card * 2 = k := by omega
        refine ⟨fun j hj ↦ ?_, hcl⟩
        have hcb := prefixStepSum_closed_bound hcl hj
        rw [prefixStepSum_add_const]; omega⟩
    rw [Fintype.card_congr (Equiv.subtypeEquivRight hiff),
      card_bool_fun_filter_card (Nat.div_le_self k 2)]

/-! ### Common prefix comparison & boundary helpers for Propositions 4.6 and 4.7 -/

private lemma wlog_ccentral_open {N k c : ℕ} (hN : 2 ≤ N) {v : Fin N} (hv : IsCCentral c v) :
    ∃ v₀ : Fin N, (v₀ : ℕ) = c ∧
      (((SimpleGraph.pathGraph N).toDigraph.adjMatrix ℤ ^ k) *ᵥ onesVec (Fin N)) v =
        (((SimpleGraph.pathGraph N).toDigraph.adjMatrix ℤ ^ k) *ᵥ onesVec (Fin N)) v₀ := by
  have hmin := (isCCentral_iff_min_eq hN c v).mp hv
  rcases le_or_gt (v : ℕ) (N - 1 - (v : ℕ)) with hle | hgt
  · have hvc : (v : ℕ) = c := (min_eq_left hle).symm.trans hmin
    exact ⟨v, hvc, rfl⟩
  · have hvc : N - 1 - (v : ℕ) = c := (min_eq_right hgt.le).symm.trans hmin
    exact ⟨⟨c, by omega⟩, rfl, pathWalk_open_mirror v ⟨c, by omega⟩ (by dsimp; omega)⟩

private lemma wlog_ccentral_closed {N k c : ℕ} (hN : 2 ≤ N) {v : Fin N} (hv : IsCCentral c v) :
    ∃ v₀ : Fin N, (v₀ : ℕ) = c ∧
      ((SimpleGraph.pathGraph N).toDigraph.adjMatrix ℤ ^ k) v v =
        ((SimpleGraph.pathGraph N).toDigraph.adjMatrix ℤ ^ k) v₀ v₀ := by
  have hmin := (isCCentral_iff_min_eq hN c v).mp hv
  rcases le_or_gt (v : ℕ) (N - 1 - (v : ℕ)) with hle | hgt
  · have hvc : (v : ℕ) = c := (min_eq_left hle).symm.trans hmin
    exact ⟨v, hvc, rfl⟩
  · have hvc : N - 1 - (v : ℕ) = c := (min_eq_right hgt.le).symm.trans hmin
    exact ⟨⟨c, by omega⟩, rfl, pathWalk_closed_mirror v ⟨c, by omega⟩ (by dsimp; omega)⟩

private lemma pathWalk_open_eq_of_lt {N₁ N₂ c k : ℕ} (hN₁ : 2 ≤ N₁) (hN₂ : 2 ≤ N₂)
    {v : Fin N₁} {w : Fin N₂} (hv : IsCCentral c v) (hw : IsCCentral c w)
    (hk₁ : c + k < N₁) (hk₂ : c + k < N₂) :
    (((SimpleGraph.pathGraph N₁).toDigraph.adjMatrix ℤ ^ k) *ᵥ onesVec (Fin N₁)) v =
      (((SimpleGraph.pathGraph N₂).toDigraph.adjMatrix ℤ ^ k) *ᵥ onesVec (Fin N₂)) w := by
  classical
  rcases wlog_ccentral_open hN₁ hv (k := k) with ⟨v₀, hv₀, hveq⟩
  rcases wlog_ccentral_open hN₂ hw (k := k) with ⟨w₀, hw₀, hweq⟩
  rw [hveq, hweq, pathGraph_mulVec_onesVec, pathGraph_mulVec_onesVec]
  refine congrArg Nat.cast (Fintype.card_congr (Equiv.subtypeEquivRight fun b ↦ ?_))
  constructor <;> intro h j hj <;> have hb := prefixStepSum_open_bound b hj <;>
    have h0 := h j hj <;> rw [prefixStepSum_add_const] at h0 ⊢ <;> omega

private lemma pathWalk_closed_eq_of_lt {N₁ N₂ c k : ℕ} (hN₁ : 2 ≤ N₁) (hN₂ : 2 ≤ N₂)
    {v : Fin N₁} {w : Fin N₂} (hv : IsCCentral c v) (hw : IsCCentral c w)
    (hk₁ : c + k / 2 < N₁) (hk₂ : c + k / 2 < N₂) :
    ((SimpleGraph.pathGraph N₁).toDigraph.adjMatrix ℤ ^ k) v v =
      ((SimpleGraph.pathGraph N₂).toDigraph.adjMatrix ℤ ^ k) w w := by
  classical
  rcases wlog_ccentral_closed hN₁ hv (k := k) with ⟨v₀, hv₀, hveq⟩
  rcases wlog_ccentral_closed hN₂ hw (k := k) with ⟨w₀, hw₀, hweq⟩
  rw [hveq, hweq, pathGraph_adjMatrix_pow_diag, pathGraph_adjMatrix_pow_diag]
  refine congrArg Nat.cast (Fintype.card_congr (Equiv.subtypeEquivRight fun b ↦ ?_))
  constructor <;> rintro ⟨h, hcl⟩ <;> refine ⟨fun j hj ↦ ?_, hcl⟩ <;>
    have hb := prefixStepSum_closed_bound hcl hj <;>
    have h0 := h j hj <;> rw [prefixStepSum_add_const] at h0 ⊢ <;> omega

private lemma prefixStepSum_ge_neg {k : ℕ} (b : Fin k → Bool) {j : ℕ} (hj : j ≤ k) :
    prefixStepSum (0 : ℤ) b j = -(k : ℤ) → j = k ∧ b = fun _ ↦ false := by
  intro heq
  have hb := prefixStepSum_open_bound b hj
  obtain rfl : j = k := by omega
  refine ⟨rfl, funext fun i ↦ ?_⟩
  by_contra htrue
  have hbi : b i = true := Bool.eq_true_of_not_eq_false htrue
  have hpos : 1 ≤ (Finset.univ.filter fun x : Fin j ↦ b x).card :=
    Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbi⟩⟩
  rw [prefixStepSum_end_int, zero_add] at heq; omega

private lemma prefixStepSum_eq_pos {k : ℕ} (b : Fin k → Bool) {j : ℕ} (hj : j ≤ k) :
    prefixStepSum (0 : ℤ) b j = (k : ℤ) → j = k ∧ b = fun _ ↦ true := by
  intro heq
  have hb := prefixStepSum_open_bound b hj
  obtain rfl : j = k := by omega
  refine ⟨rfl, funext fun i ↦ ?_⟩
  by_contra hfalse
  have hbi : b i = false := Bool.eq_false_iff.mpr hfalse
  have hsub : (Finset.univ.filter fun x : Fin j ↦ b x) ⊆ Finset.univ.erase i := fun x hx ↦ by
    rw [Finset.mem_filter] at hx
    exact Finset.mem_erase.mpr ⟨fun hxi ↦ by subst hxi; simp [hbi] at hx, Finset.mem_univ _⟩
  set c := (Finset.univ.filter fun x : Fin j ↦ b x).card
  have hcard : c ≤ j - 1 := by
    have hc := (Finset.card_le_card hsub).trans_eq (Finset.card_erase_of_mem (Finset.mem_univ i))
    rw [Finset.card_fin] at hc
    exact hc
  have hj1 : 1 ≤ j := Fin.pos i
  rw [prefixStepSum_end_int, zero_add] at heq
  change ((c : ℤ) * 2 - (j : ℤ)) = (j : ℤ) at heq
  omega

private lemma card_fin_lt_eq {N j : ℕ} (hj : j ≤ N) :
    (Finset.univ.filter fun i : Fin N ↦ (i : ℕ) < j).card = j := by
  rw [← Fintype.card_coe]
  exact (Fintype.card_congr
    ⟨fun ⟨i, hi⟩ ↦ ⟨i.1, (mem_filter.mp hi).2⟩, fun i ↦ ⟨⟨i.1, by omega⟩, by simp⟩,
     fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩).trans (Fintype.card_fin j)

private lemma prefixStepSum_closed_hit_neg {n : ℕ} (b : Fin (2 * n) → Bool)
    (hcl : (Finset.univ.filter fun i : Fin (2 * n) ↦ b i).card * 2 = 2 * n)
    {j : ℕ} (hj : j ≤ 2 * n) :
    prefixStepSum (0 : ℤ) b j = -(n : ℤ) → j = n ∧ b = fun i ↦ decide (n ≤ i.1) := by
  intro heq
  let sT := Finset.univ.filter fun i : Fin (2 * n) ↦ b i ∧ (i : ℕ) < j
  let sF := Finset.univ.filter fun i : Fin (2 * n) ↦ !b i ∧ (i : ℕ) < j
  have hs_sum : sT.card + sF.card = j := by
    have hdisj : Disjoint sT sF := Finset.disjoint_left.mpr fun i h1 h2 ↦ by
      simp only [sT, sF, mem_filter] at h1 h2; simp [h1.2.1] at h2
    have hunion : sT ∪ sF = Finset.univ.filter fun i : Fin (2 * n) ↦ (i : ℕ) < j := by
      ext i; simp only [sT, sF, mem_union, mem_filter, mem_univ, true_and]; cases b i <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion, card_fin_lt_eq hj]
  have hsF_le : sF.card ≤ n := by
    have hsum := filter_not_bool_card_add b
    have := Finset.card_le_card (show sF ⊆ Finset.univ.filter fun i : Fin (2 * n) ↦ !b i from
      fun i hi ↦ by simp only [sF, mem_filter, mem_univ, true_and] at hi ⊢; exact hi.1)
    omega
  rw [prefixStepSum_split_card] at heq
  have hsT0 : sT.card = 0 := by change (sT.card : ℤ) - (sF.card : ℤ) = -(n : ℤ) at heq; omega
  have hsFn : sF.card = n := by change (sT.card : ℤ) - (sF.card : ℤ) = -(n : ℤ) at heq; omega
  obtain rfl : j = n := by omega
  refine ⟨rfl, funext fun i ↦ ?_⟩
  by_cases hin : (i : ℕ) < j
  · have hni : i ∉ sT := by rw [Finset.card_eq_zero.mp hsT0]; simp
    simp only [sT, mem_filter, mem_univ, true_and] at hni
    simp [Bool.eq_false_iff.mpr fun hbt ↦ hni ⟨hbt, hin⟩, show ¬ j ≤ (i : ℕ) by omega]
  · have hge : j ≤ (i : ℕ) := by omega
    by_contra hfalse
    have hbi : b i = false := by
      have ht : decide (j ≤ (i : ℕ)) = true := decide_eq_true hge
      rw [ht] at hfalse; exact Bool.eq_false_iff.mpr hfalse
    have hsub : insert i sF ⊆ Finset.univ.filter fun x : Fin (2 * j) ↦ !b x := fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx
      · simp [hbi]
      · simp only [sF, mem_filter, mem_univ, true_and] at hx ⊢; exact hx.1
    have hnot : i ∉ sF := by simp only [sF, mem_filter, mem_univ, true_and]; omega
    have hsum := filter_not_bool_card_add b
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnot, hsFn] at hle; omega

private lemma prefixStepSum_closed_hit_pos {n : ℕ} (b : Fin (2 * n) → Bool)
    (hcl : (Finset.univ.filter fun i : Fin (2 * n) ↦ b i).card * 2 = 2 * n)
    {j : ℕ} (hj : j ≤ 2 * n) :
    prefixStepSum (0 : ℤ) b j = (n : ℤ) → j = n ∧ b = fun i ↦ decide (i.1 < n) := by
  intro heq
  have hcl' : (Finset.univ.filter fun i : Fin (2 * n) ↦ !b i).card * 2 = 2 * n := by
    have := filter_not_bool_card_add b; omega
  rcases prefixStepSum_closed_hit_neg (fun i ↦ !b i) hcl' hj
    (by rw [prefixStepSum_neg_steps, heq]; ring) with ⟨hjn, hbeq⟩
  refine ⟨hjn, funext fun i ↦ ?_⟩
  have hbi := congrFun hbeq i
  cases h : b i <;> by_cases hin : (i : ℕ) < n
  · exfalso
    rw [h, decide_eq_false (by omega)] at hbi
    cases hbi
  · simp [hin]
  · simp [hin]
  · exfalso
    rw [h, decide_eq_true (by omega)] at hbi
    cases hbi

private lemma card_subtype_add_one {α : Type*} [Fintype α]
    (P Q : α → Prop) [DecidablePred P] [DecidablePred Q] (a₀ : α)
    (hiff : ∀ a, Q a ↔ P a ∨ a = a₀) (hnot : ¬ P a₀) :
    Fintype.card { a : α // P a } + 1 = Fintype.card { a : α // Q a } := by
  classical
  have e : { a : α // Q a } ≃ Option { a : α // P a } :=
    ⟨fun ⟨a, ha⟩ ↦ if h : P a then some ⟨a, h⟩ else none,
     fun | some ⟨a, ha⟩ => ⟨a, (hiff a).mpr (Or.inl ha)⟩ | none => ⟨a₀, (hiff a₀).mpr (Or.inr rfl)⟩,
     fun ⟨a, ha⟩ ↦ by
       by_cases hpa : P a
       · simp [hpa]
       · obtain rfl : a = a₀ := ((hiff a).mp ha).resolve_left hpa; simp [hpa],
     fun | some ⟨a, ha⟩ => by simp [ha] | none => by simp [hnot]⟩
  rw [Fintype.card_congr e, Fintype.card_option]

/-! ### Proposition 4.6 (`pro:walk_of_odd_path_graph`) -/

/-- Proposition 4.6(i), first half (`\label{pro:walk_of_odd_path_graph}`, `paper.tex:679-728`):
open $n$-walks from the $(n - 1)$-central vertex of $P_{2n-1}$ equal $2^n - 2$, while those in
$P_{2n-1+2^m}$ equal $2^n - 1$. -/
theorem walk_of_odd_path_graph_i_open {m n : ℕ} (hn : 2 ≤ n)
    {v : Fin (2 * n - 1)} {w : Fin (2 * n - 1 + 2 ^ m)}
    (hv : IsCCentral (n - 1) v) (hw : IsCCentral (n - 1) w) :
    (((SimpleGraph.pathGraph (2 * n - 1)).toDigraph.adjMatrix ℤ ^ n) *ᵥ
        onesVec (Fin (2 * n - 1))) v = (2 : ℤ) ^ n - 2 ∧
      (((SimpleGraph.pathGraph (2 * n - 1 + 2 ^ m)).toDigraph.adjMatrix ℤ ^ n) *ᵥ
        onesVec (Fin (2 * n - 1 + 2 ^ m))) w = (2 : ℤ) ^ n - 1 := by
  classical
  have hm1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hv_eq : (v : ℕ) = n - 1 := by
    have hmin := (isCCentral_iff_min_eq (by omega) (n - 1) v).mp hv
    have hle1 : n - 1 ≤ (v : ℕ) := hmin ▸ min_le_left _ _
    have hle2 : n - 1 ≤ 2 * n - 1 - 1 - (v : ℕ) := hmin ▸ min_le_right _ _
    omega
  rcases wlog_ccentral_open (by omega) hw (k := n) with ⟨w₀, hw₀, hweq⟩
  rw [hweq, pathGraph_mulVec_onesVec, pathGraph_mulVec_onesVec]
  let bF : Fin n → Bool := fun _ ↦ false
  let bT : Fin n → Bool := fun _ ↦ true
  have hbFT : bF ≠ bT := fun h ↦ by have := congrFun h ⟨0, by omega⟩; simp [bF, bT] at this
  have hsumF : prefixStepSum (0 : ℤ) bF n = -(n : ℤ) := by
    rw [prefixStepSum_end_int, zero_add, show (Finset.univ.filter fun i : Fin n ↦ bF i).card = 0 by
      simp [bF]]
    omega
  have hsumT : prefixStepSum (0 : ℤ) bT n = (n : ℤ) := by
    rw [prefixStepSum_end_int, zero_add, show (Finset.univ.filter fun i : Fin n ↦ bT i).card = n by
      simp [bT]]
    omega
  have hw_iff : ∀ b : Fin n → Bool, PathWalkValid w₀ b ↔ b ≠ bF := fun b ↦ by
    constructor
    · intro h heq; subst heq
      have h0 := (h n (le_refl n)).1
      rw [prefixStepSum_add_const, hw₀, hsumF] at h0; omega
    · intro hne j hj
      have hb := prefixStepSum_open_bound b hj
      rw [prefixStepSum_add_const, hw₀]
      have hlo : -(n : ℤ) + 1 ≤ prefixStepSum (0 : ℤ) b j := by
        by_contra hlt; exact hne (prefixStepSum_ge_neg b hj (by omega)).2
      omega
  have hv_iff : ∀ b : Fin n → Bool, PathWalkValid v b ↔ PathWalkValid w₀ b ∧ b ≠ bT :=
    fun b ↦ by
    constructor
    · intro h
      refine ⟨(hw_iff b).mpr fun heq ↦ ?_, fun heq ↦ ?_⟩
      · subst heq; have h0 := (h n (le_refl n)).1
        rw [prefixStepSum_add_const, hv_eq, hsumF] at h0; omega
      · subst heq; have h1 := (h n (le_refl n)).2
        rw [prefixStepSum_add_const, hv_eq, hsumT] at h1; omega
    · rintro ⟨hw_b, hneT⟩ j hj
      have hw_j := hw_b j hj
      have hb := prefixStepSum_open_bound b hj
      rw [prefixStepSum_add_const, hv_eq]; rw [prefixStepSum_add_const, hw₀] at hw_j
      have hhi : prefixStepSum (0 : ℤ) b j ≤ (n : ℤ) - 1 := by
        by_contra hgt; exact hneT (prefixStepSum_eq_pos b hj (by omega)).2
      omega
  have hw_add := card_subtype_add_one (fun b : Fin n → Bool ↦ b ≠ bF) (fun _ ↦ True) bF
    (fun b ↦ by by_cases h : b = bF <;> simp [h]) (by simp)
  have hfull : Fintype.card { _b : Fin n → Bool // True } = 2 ^ n := by
    rw [Fintype.card_subtype_true, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hw_card : Fintype.card { b : Fin n → Bool // PathWalkValid w₀ b } = 2 ^ n - 1 := by
    rw [Fintype.card_congr (Equiv.subtypeEquivRight hw_iff)]; omega
  have hv_add := card_subtype_add_one (PathWalkValid v) (PathWalkValid w₀) bT
    (fun b ↦ by rw [hv_iff]; by_cases h2 : b = bT <;> simp [h2, (hw_iff bT).mpr hbFT.symm])
    (fun h ↦ by
      have h2 := (h n (le_refl n)).2; rw [prefixStepSum_add_const, hv_eq, hsumT] at h2; omega)
  have h2pow : 2 ≤ 2 ^ n := le_trans (by decide : 2 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by omega) hn)
  have hv_card : Fintype.card { b : Fin n → Bool // PathWalkValid v b } = 2 ^ n - 2 := by omega
  have h1 : 1 ≤ 2 ^ n := by omega
  rw [hv_card, hw_card]
  constructor
  · rw [Nat.cast_sub h2pow]; push_cast; rfl
  · rw [Nat.cast_sub h1]; push_cast; rfl

/-- Proposition 4.6(i), second half (`\label{pro:walk_of_odd_path_graph}`, `paper.tex:679-728`):
closed $2n$-walks from the $(n - 1)$-central vertex of $P_{2n-1}$ equal $\binom{2n}{n} - 2$, while
those in $P_{2n-1+2^m}$ equal $\binom{2n}{n} - 1$. -/
theorem walk_of_odd_path_graph_i_closed {m n : ℕ} (hn : 2 ≤ n)
    {v : Fin (2 * n - 1)} {w : Fin (2 * n - 1 + 2 ^ m)}
    (hv : IsCCentral (n - 1) v) (hw : IsCCentral (n - 1) w) :
    ((SimpleGraph.pathGraph (2 * n - 1)).toDigraph.adjMatrix ℤ ^ (2 * n)) v v =
        ((2 * n).choose n : ℤ) - 2 ∧
      ((SimpleGraph.pathGraph (2 * n - 1 + 2 ^ m)).toDigraph.adjMatrix ℤ ^ (2 * n)) w w =
        ((2 * n).choose n : ℤ) - 1 := by
  classical
  have hm1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hv_eq : (v : ℕ) = n - 1 := by
    have hmin := (isCCentral_iff_min_eq (by omega) (n - 1) v).mp hv
    have hle1 : n - 1 ≤ (v : ℕ) := hmin ▸ min_le_left _ _
    have hle2 : n - 1 ≤ 2 * n - 1 - 1 - (v : ℕ) := hmin ▸ min_le_right _ _
    omega
  rcases wlog_ccentral_closed (by omega) hw (k := 2 * n) with ⟨w₀, hw₀, hweq⟩
  rw [hweq, pathGraph_adjMatrix_pow_diag, pathGraph_adjMatrix_pow_diag]
  let bL : Fin (2 * n) → Bool := fun i ↦ decide (n ≤ i.1)
  let bR : Fin (2 * n) → Bool := fun i ↦ decide (i.1 < n)
  have hcardR : (Finset.univ.filter fun i : Fin (2 * n) ↦ bR i).card = n := by
    rw [show (Finset.univ.filter fun i : Fin (2 * n) ↦ bR i) =
      Finset.univ.filter fun i : Fin (2 * n) ↦ (i : ℕ) < n by ext i; simp [bR]]
    exact card_fin_lt_eq (by omega)
  have hcardL : (Finset.univ.filter fun i : Fin (2 * n) ↦ bL i).card = n := by
    have hlt : (Finset.univ.filter fun i : Fin (2 * n) ↦ !bL i).card = n := by
      rw [show (Finset.univ.filter fun i : Fin (2 * n) ↦ !bL i) =
        Finset.univ.filter fun i : Fin (2 * n) ↦ (i : ℕ) < n by ext i; simp [bL]]
      exact card_fin_lt_eq (by omega)
    have := filter_not_bool_card_add bL; omega
  have hbLR : bL ≠ bR := fun h ↦ by
    have h0 := congrFun h ⟨0, by omega⟩
    dsimp [bL, bR] at h0
    have h1 : decide (n ≤ 0) = false := decide_eq_false (by omega)
    have h2 : decide (0 < n) = true := decide_eq_true (by omega)
    rw [h1, h2] at h0
    cases h0
  have hsumL : prefixStepSum (0 : ℤ) bL n = -(n : ℤ) := by
    rw [prefixStepSum_split_card]
    have hT0 : (Finset.univ.filter fun i : Fin (2 * n) ↦ bL i ∧ (i : ℕ) < n) = ∅ := by
      ext i; simp [bL]
    have hFn : (Finset.univ.filter fun i : Fin (2 * n) ↦ !bL i ∧ (i : ℕ) < n) =
        Finset.univ.filter fun i : Fin (2 * n) ↦ (i : ℕ) < n := by
      ext i; simp [bL]
    rw [hT0, hFn, card_empty, card_fin_lt_eq (by omega)]; ring
  have hsumR : prefixStepSum (0 : ℤ) bR n = (n : ℤ) := by
    rw [prefixStepSum_split_card]
    have hTn : (Finset.univ.filter fun i : Fin (2 * n) ↦ bR i ∧ (i : ℕ) < n) =
        Finset.univ.filter fun i : Fin (2 * n) ↦ (i : ℕ) < n := by
      ext i; simp [bR]
    have hF0 : (Finset.univ.filter fun i : Fin (2 * n) ↦ !bR i ∧ (i : ℕ) < n) = ∅ := by
      ext i; simp [bR]
    rw [hTn, hF0, card_empty, card_fin_lt_eq (by omega)]; ring
  have hw_iff : ∀ b : Fin (2 * n) → Bool,
      (PathWalkValid w₀ b ∧ (Finset.univ.filter fun i : Fin (2 * n) ↦ b i).card * 2 = 2 * n) ↔
        ((Finset.univ.filter fun i : Fin (2 * n) ↦ b i).card = n ∧ b ≠ bL) := fun b ↦ by
    constructor
    · rintro ⟨h, hcl⟩; refine ⟨by omega, fun heq ↦ ?_⟩
      subst heq; have h0 := (h n (by omega)).1
      rw [prefixStepSum_add_const, hw₀, hsumL] at h0; omega
    · rintro ⟨hcard, hne⟩
      have hcl : (Finset.univ.filter fun i : Fin (2 * n) ↦ b i).card * 2 = 2 * n := by omega
      refine ⟨fun j hj ↦ ?_, hcl⟩
      have hb := prefixStepSum_closed_bound hcl hj
      rw [show 2 * n / 2 = n by omega] at hb
      rw [prefixStepSum_add_const, hw₀]
      have hlo : -(n : ℤ) + 1 ≤ prefixStepSum (0 : ℤ) b j := by
        by_contra hlt; exact hne (prefixStepSum_closed_hit_neg b hcl hj (by omega)).2
      omega
  have hv_iff : ∀ b : Fin (2 * n) → Bool,
      (PathWalkValid v b ∧ (Finset.univ.filter fun i : Fin (2 * n) ↦ b i).card * 2 = 2 * n) ↔
        (PathWalkValid w₀ b ∧ (Finset.univ.filter fun i : Fin (2 * n) ↦ b i).card * 2 = 2 * n) ∧
          b ≠ bR := fun b ↦ by
    constructor
    · rintro ⟨h, hcl⟩
      refine ⟨⟨fun j hj ↦ ?_, hcl⟩, fun heq ↦ ?_⟩
      · have hpos := h j hj; rw [prefixStepSum_add_const, hw₀]
        rw [prefixStepSum_add_const, hv_eq] at hpos; omega
      · subst heq; have h1 := (h n (by omega)).2
        rw [prefixStepSum_add_const, hv_eq, hsumR] at h1; omega
    · rintro ⟨⟨hw_b, hcl⟩, hneR⟩
      refine ⟨fun j hj ↦ ?_, hcl⟩
      have hw_j := hw_b j hj; have hb := prefixStepSum_closed_bound hcl hj
      rw [show 2 * n / 2 = n by omega] at hb
      rw [prefixStepSum_add_const, hv_eq]; rw [prefixStepSum_add_const, hw₀] at hw_j
      have hhi : prefixStepSum (0 : ℤ) b j ≤ (n : ℤ) - 1 := by
        by_contra hgt; exact hneR (prefixStepSum_closed_hit_pos b hcl hj (by omega)).2
      omega
  have hw_add := card_subtype_add_one
    (fun b : Fin (2 * n) → Bool ↦ (Finset.univ.filter fun i : Fin (2 * n) ↦ b i).card = n ∧ b ≠ bL)
    (fun b : Fin (2 * n) → Bool ↦ (Finset.univ.filter fun i : Fin (2 * n) ↦ b i).card = n)
    bL (fun b ↦ by by_cases h2 : b = bL <;> simp [h2, hcardL]) (fun h ↦ h.2 rfl)
  have hfull := card_bool_fun_filter_card (show n ≤ 2 * n by omega)
  have hw_card : Fintype.card { b : Fin (2 * n) → Bool // PathWalkValid w₀ b ∧
      (Finset.univ.filter fun i : Fin (2 * n) ↦ b i).card * 2 = 2 * n } = (2 * n).choose n - 1 := by
    rw [Fintype.card_congr (Equiv.subtypeEquivRight hw_iff)]; omega
  have hv_add := card_subtype_add_one
    (fun b : Fin (2 * n) → Bool ↦ PathWalkValid v b ∧
      (Finset.univ.filter fun i : Fin (2 * n) ↦ b i).card * 2 = 2 * n)
    (fun b : Fin (2 * n) → Bool ↦ PathWalkValid w₀ b ∧
      (Finset.univ.filter fun i : Fin (2 * n) ↦ b i).card * 2 = 2 * n)
    bR (fun b ↦ by
      rw [hv_iff]; by_cases h2 : b = bR <;> simp [h2, (hw_iff bR).mpr ⟨hcardR, hbLR.symm⟩])
    (fun ⟨h, _⟩ ↦ by
      have h1 := (h n (by omega)).2; rw [prefixStepSum_add_const, hv_eq, hsumR] at h1; omega)
  have hchoose_ge : 2 ≤ (2 * n).choose n := by
    have h4 : (2 * 2).choose 2 = 6 := by decide
    have h1 := Nat.choose_le_choose 2 (show 2 * 2 ≤ 2 * n by omega)
    have h2 := Nat.choose_le_middle 2 (2 * n)
    rw [show 2 * n / 2 = n by omega] at h2; omega
  rw [show Fintype.card { b : Fin (2 * n) → Bool // PathWalkValid v b ∧
    (Finset.univ.filter fun i : Fin (2 * n) ↦ b i).card * 2 = 2 * n } = (2 * n).choose n - 2 by
    omega, hw_card]
  constructor <;> omega

/-- Proposition 4.6(ii) (`\label{pro:walk_of_odd_path_graph}`, `paper.tex:696-699`): open $k$-walks
for $c < n - 1$ and $k \le n$ match between $P_{2n-1}$ and $P_{2n-1+2^m}$. -/
theorem walk_of_odd_path_graph_ii {m n c k : ℕ} (hn : 2 ≤ n)
    {v : Fin (2 * n - 1)} {w : Fin (2 * n - 1 + 2 ^ m)}
    (hv : IsCCentral c v) (hw : IsCCentral c w) (hc : c < n - 1) (hk : k ≤ n) :
    (((SimpleGraph.pathGraph (2 * n - 1)).toDigraph.adjMatrix ℤ ^ k) *ᵥ
        onesVec (Fin (2 * n - 1))) v =
      (((SimpleGraph.pathGraph (2 * n - 1 + 2 ^ m)).toDigraph.adjMatrix ℤ ^ k) *ᵥ
        onesVec (Fin (2 * n - 1 + 2 ^ m))) w :=
  have hm1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  pathWalk_open_eq_of_lt (by omega) (by omega) hv hw (by omega) (by omega)

/-- Proposition 4.6(iii) (`\label{pro:walk_of_odd_path_graph}`, `paper.tex:700-703`): closed
$k$-walks for $c \le n - 1$ and $k \le 2n - 1$ match between $P_{2n-1}$ and $P_{2n-1+2^m}$. -/
theorem walk_of_odd_path_graph_iii {m n c k : ℕ} (hn : 2 ≤ n)
    {v : Fin (2 * n - 1)} {w : Fin (2 * n - 1 + 2 ^ m)}
    (hv : IsCCentral c v) (hw : IsCCentral c w) (hc : c ≤ n - 1) (hk : k ≤ 2 * n - 1) :
    ((SimpleGraph.pathGraph (2 * n - 1)).toDigraph.adjMatrix ℤ ^ k) v v =
      ((SimpleGraph.pathGraph (2 * n - 1 + 2 ^ m)).toDigraph.adjMatrix ℤ ^ k) w w :=
  have hm1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  pathWalk_closed_eq_of_lt (by omega) (by omega) hv hw (by omega) (by omega)

/-- Proposition 4.6(iv) (`\label{pro:walk_of_odd_path_graph}`, `paper.tex:704-708`): closed
$2n$-walks for $c < n - 1$ match between $P_{2n-1}$ and $P_{2n-1+2^m}$. -/
theorem walk_of_odd_path_graph_iv {m n c : ℕ} (hn : 2 ≤ n)
    {v : Fin (2 * n - 1)} {w : Fin (2 * n - 1 + 2 ^ m)}
    (hv : IsCCentral c v) (hw : IsCCentral c w) (hc : c < n - 1) :
    ((SimpleGraph.pathGraph (2 * n - 1)).toDigraph.adjMatrix ℤ ^ (2 * n)) v v =
      ((SimpleGraph.pathGraph (2 * n - 1 + 2 ^ m)).toDigraph.adjMatrix ℤ ^ (2 * n)) w w :=
  have hm1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  pathWalk_closed_eq_of_lt (by omega) (by omega) hv hw (by omega) (by omega)

/-! ### Proposition 4.7 (`pro:walk_of_even_path_graph`) and Repaired 4.7(ii) Counterexample -/

/-- Proposition 4.7(i) (`\label{pro:walk_of_even_path_graph}`, `paper.tex:736-739`): for
$c = n - 1$, open $(n+1)$-walks from a $c$-central vertex of $P_{2n}$ and of $P_{2n+2^m}$ differ by
$1$. -/
theorem walk_of_even_path_graph_i {m n : ℕ} (hn : 2 ≤ n)
    {v : Fin (2 * n)} {w : Fin (2 * n + 2 ^ m)}
    (hv : IsCCentral (n - 1) v) (hw : IsCCentral (n - 1) w) :
    (((SimpleGraph.pathGraph (2 * n)).toDigraph.adjMatrix ℤ ^ (n + 1)) *ᵥ onesVec (Fin (2 * n))) v +
        1 =
      (((SimpleGraph.pathGraph (2 * n + 2 ^ m)).toDigraph.adjMatrix ℤ ^ (n + 1)) *ᵥ
        onesVec (Fin (2 * n + 2 ^ m))) w := by
  classical
  have hm1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  rcases wlog_ccentral_open (by omega) hv (k := n + 1) with ⟨v₀, hv₀, hveq⟩
  rcases wlog_ccentral_open (by omega) hw (k := n + 1) with ⟨w₀, hw₀, hweq⟩
  rw [hveq, hweq, pathGraph_mulVec_onesVec, pathGraph_mulVec_onesVec]
  let bT : Fin (n + 1) → Bool := fun _ ↦ true
  have hsumT : prefixStepSum (0 : ℤ) bT (n + 1) = (n : ℤ) + 1 := by
    rw [prefixStepSum_end_int, zero_add, show (Finset.univ.filter fun i : Fin (n + 1) ↦ bT i).card =
      n + 1 by simp [bT]]
    push_cast; ring
  have hbT_w : PathWalkValid w₀ bT := fun j hj ↦ by
    have hb := prefixStepSum_open_bound bT hj
    have hbT : ∀ i, bT i = true := fun _ ↦ rfl
    have hnonneg : 0 ≤ prefixStepSum (0 : ℤ) bT j := by
      rw [prefixStepSum_def, zero_add]
      exact sum_nonneg fun i _ ↦ by simp only [hbT, ↓reduceIte]; split_ifs <;> decide
    rw [prefixStepSum_add_const, hw₀]; omega
  have hv_iff : ∀ b : Fin (n + 1) → Bool, PathWalkValid v₀ b ↔ PathWalkValid w₀ b ∧ b ≠ bT :=
    fun b ↦ by
    constructor
    · intro h
      refine ⟨fun j hj ↦ ?_, fun heq ↦ ?_⟩
      · have hpos := h j hj; rw [prefixStepSum_add_const, hw₀]
        rw [prefixStepSum_add_const, hv₀] at hpos; omega
      · subst heq; have h1 := (h (n + 1) (le_refl _)).2
        rw [prefixStepSum_add_const, hv₀, hsumT] at h1; omega
    · rintro ⟨hw_b, hneT⟩ j hj
      have hw_j := hw_b j hj; have hb := prefixStepSum_open_bound b hj
      rw [prefixStepSum_add_const, hv₀]; rw [prefixStepSum_add_const, hw₀] at hw_j
      have hhi : prefixStepSum (0 : ℤ) b j ≤ (n : ℤ) := by
        by_contra hgt; exact hneT (prefixStepSum_eq_pos b hj (by omega)).2
      omega
  have hadd := card_subtype_add_one (PathWalkValid v₀) (PathWalkValid w₀) bT
    (fun b ↦ by rw [hv_iff]; by_cases h2 : b = bT <;> simp [h2, hbT_w])
    (fun h ↦ by have h2 := (h (n + 1) (le_refl _)).2
                rw [prefixStepSum_add_const, hv₀, hsumT] at h2; omega)
  exact_mod_cast hadd

/-- Proposition 4.7(ii) (`\label{pro:walk_of_even_path_graph}`, `paper.tex:740-743`), repaired by
excluding the boundary case $(c, k) = (n - 1, n + 1)$ (equivalently $c + k \le 2n - 1$). -/
theorem walk_of_even_path_graph_ii {m n c k : ℕ} (hn : 2 ≤ n)
    {v : Fin (2 * n)} {w : Fin (2 * n + 2 ^ m)}
    (hv : IsCCentral c v) (hw : IsCCentral c w)
    (hc : c ≤ n - 1) (hk : k ≤ n + 1) (hne : ¬ (c = n - 1 ∧ k = n + 1)) :
    (((SimpleGraph.pathGraph (2 * n)).toDigraph.adjMatrix ℤ ^ k) *ᵥ onesVec (Fin (2 * n))) v =
      (((SimpleGraph.pathGraph (2 * n + 2 ^ m)).toDigraph.adjMatrix ℤ ^ k) *ᵥ
        onesVec (Fin (2 * n + 2 ^ m))) w :=
  have hm1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hsum : c + k < 2 * n := by omega
  pathWalk_open_eq_of_lt (by omega) (by omega) hv hw hsum (by omega)

/-- Proposition 4.7(iii) (`\label{pro:walk_of_even_path_graph}`, `paper.tex:744-747`): closed
$k$-walks for $c \le n - 1$ and $k \le 2n + 1$ match between $P_{2n}$ and $P_{2n+2^m}$. -/
theorem walk_of_even_path_graph_iii {m n c k : ℕ} (hn : 2 ≤ n)
    {v : Fin (2 * n)} {w : Fin (2 * n + 2 ^ m)}
    (hv : IsCCentral c v) (hw : IsCCentral c w) (hc : c ≤ n - 1) (hk : k ≤ 2 * n + 1) :
    ((SimpleGraph.pathGraph (2 * n)).toDigraph.adjMatrix ℤ ^ k) v v =
      ((SimpleGraph.pathGraph (2 * n + 2 ^ m)).toDigraph.adjMatrix ℤ ^ k) w w :=
  have hm1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  pathWalk_closed_eq_of_lt (by omega) (by omega) hv hw (by omega) (by omega)

/-- Counterexample witnessing that the unguarded statement of Proposition 4.7(ii)
(`paper.tex:740-743`) fails at $n = 2, m = 1, c = 1, k = 3$ (`5 ≠ 6`). -/
theorem walk_of_even_path_graph_ii_counterexample :
    ∃ (m n c k : ℕ) (v : Fin (2 * n)) (w : Fin (2 * n + 2 ^ m)),
      2 ≤ n ∧ IsCCentral c v ∧ IsCCentral c w ∧ c ≤ n - 1 ∧ k ≤ n + 1 ∧
        (((SimpleGraph.pathGraph (2 * n)).toDigraph.adjMatrix ℤ ^ k) *ᵥ onesVec (Fin (2 * n))) v ≠
          (((SimpleGraph.pathGraph (2 * n + 2 ^ m)).toDigraph.adjMatrix ℤ ^ k) *ᵥ
            onesVec (Fin (2 * n + 2 ^ m))) w := by
  have hv1 : IsCCentral 1 (⟨1, by omega⟩ : Fin (2 * 2)) :=
    (isCCentral_iff_min_eq (by omega) 1 ⟨1, by omega⟩).mpr (by decide)
  have hw1 : IsCCentral 1 (⟨1, by omega⟩ : Fin (2 * 2 + 2 ^ 1)) :=
    (isCCentral_iff_min_eq (by omega) 1 ⟨1, by omega⟩).mpr (by decide)
  refine ⟨1, 2, 1, 3, ⟨1, by omega⟩, ⟨1, by omega⟩, by omega, hv1, hw1, by omega, by omega, ?_⟩
  have hdiff := walk_of_even_path_graph_i (m := 1) (n := 2) (by omega) hv1 hw1
  rw [show (2 + 1 : ℕ) = 3 by rfl] at hdiff
  intro heq
  rw [heq] at hdiff
  omega

end Papers.arxiv_2511_08333
