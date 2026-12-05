module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Cheng Cheng, Baixiang Wu, Jun Xian, "Conjugate phase retrieval on graphs and with applications in
shift-invariant spaces", arXiv:2507.22468 (v1), https://arxiv.org/abs/2507.22468v1. Original paper
copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2507_22468/README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.Circulant
public import Papers.arxiv_2507_22468.GraphTriangle

/-!
# Distance-2 Circulant Graphs on `ℤ` and `ZMod N`, Counterexamples, and 8-Vertex Instances

This module formalizes distance-2 circulant graphs on `ℤ` and `ZMod N` using Mathlib's canonical
`SimpleGraph.circulantGraph` carrier, proving connectivity of the auxiliary triangle graph `G_f`
and conjugate phase retrieval (Theorem 2.5 `\label{PW.adj.thm1}`), together with the `N = 6`
connectivity counterexample (`N = 2` 3-clique nonemptiness sharpness check) and the 8-vertex
instances from Example 2.6 of Cheng, Wu, and Xian (`arXiv:2507.22468v1`).

## Main declarations

* `Papers.arxiv_2507_22468.circulant12Int` and
  `Papers.arxiv_2507_22468.circulant12ZMod`: distance-2 circulant simple graphs
  `SimpleGraph.circulantGraph {1, 2}` on `ℤ` and `ZMod N`.
* `Papers.arxiv_2507_22468.connected_nonCollinearTriangleGraph_circulant12Int`,
  `Papers.arxiv_2507_22468.conjugatePhaseEquiv_of_circulant12Int`,
  `Papers.arxiv_2507_22468.connected_nonCollinearTriangleGraph_circulant12ZMod`, and
  `Papers.arxiv_2507_22468.conjugatePhaseEquiv_of_circulant12ZMod`: triangle-graph connectivity
  and conjugate phase retrieval on distance-2 circulant graphs.
* `Papers.arxiv_2507_22468.not_connected_nonCollinearTriangleGraph_circulant12ZMod_six` and
  `Papers.arxiv_2507_22468.not_connected_nonCollinearTriangleGraph_circulant12ZMod_two`:
  `N = 6` connectivity counterexample and `N = 2` 3-clique nonemptiness sharpness check.
* `Papers.arxiv_2507_22468.example_twoReferenceGraph_zmod8` and
  `Papers.arxiv_2507_22468.example_circulant12ZMod_eight`: 8-vertex graph instances.

## Source correspondence

* Section 2, Theorem 2.5, and Example 2.6 in `arXiv:2507.22468v1`.

## Formalization Notes

On `ZMod 6`, the step-2 3-clique `{0, 2, 4}` isolates a collinear triangle in `G_f` under
consecutive non-collinearity; `G_f` is connected for `N ∈ {3, 4, 5}` and `N ≥ 7` (and over `ℤ`),
while conjugate phase retrieval holds for all `N : ℕ`. See `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_22468

/-! ### Distance-2 circulant graphs via `SimpleGraph.circulantGraph` -/

/-- The distance-2 circulant simple graph on `ℤ` with jump set `Q = {1, 2}`. -/
abbrev circulant12Int : SimpleGraph ℤ :=
  SimpleGraph.circulantGraph ({1, 2} : Set ℤ)

/-- Adjacency characterization in `circulant12Int`. -/
theorem circulant12Int_adj_iff (n m : ℤ) :
    circulant12Int.Adj n m ↔ n ≠ m ∧ (m - n = 1 ∨ m - n = -1 ∨ m - n = 2 ∨ m - n = -2) := by
  simp only [circulant12Int, SimpleGraph.circulantGraph_adj, Set.mem_insert_iff,
    Set.mem_singleton_iff, and_congr_right_iff]
  intro _
  omega

/-- The distance-2 circulant simple graph on `ZMod N` with jump set `Q = {1, 2}`. -/
abbrev circulant12ZMod (N : ℕ) : SimpleGraph (ZMod N) :=
  SimpleGraph.circulantGraph ({1, 2} : Set (ZMod N))

/-- Adjacency characterization in `circulant12ZMod N`. -/
theorem circulant12ZMod_adj_iff (N : ℕ) (n m : ZMod N) :
    (circulant12ZMod N).Adj n m ↔
      n ≠ m ∧ (m - n = 1 ∨ m - n = -1 ∨ m - n = 2 ∨ m - n = -2) := by
  simp only [circulant12ZMod, SimpleGraph.circulantGraph_adj, Set.mem_insert_iff,
    Set.mem_singleton_iff, and_congr_right_iff]
  intro _
  constructor
  · rintro ((h | h) | (h | h))
    · right; left; rw [← neg_sub, h]
    · right; right; right; rw [← neg_sub, h]
    · left; exact h
    · right; right; left; exact h
  · rintro (h | h | h | h)
    · right; left; exact h
    · left; left; rw [← neg_sub, h, neg_neg]
    · right; right; exact h
    · left; right; rw [← neg_sub, h, neg_neg]

/-! ### Distance-2 circulant graph on `ℤ` (Theorem 2.5) -/

private def circulantIntTriangle (n : ℤ) : Triangle circulant12Int :=
  ⟨{n, n + 1, n + 2}, by
    rw [SimpleGraph.is3Clique_triple_iff,
      circulant12Int_adj_iff, circulant12Int_adj_iff, circulant12Int_adj_iff]
    refine ⟨⟨by omega, Or.inl (by omega)⟩, ⟨by omega, Or.inr (Or.inr (Or.inl (by omega)))⟩,
      ⟨by omega, Or.inl (by omega)⟩⟩⟩

private theorem circulantIntTriangle_eq_any {t : Triangle circulant12Int} :
    ∃ n : ℤ, t = circulantIntTriangle n := by
  obtain ⟨a, b, c, hab, hac, hbc, ht⟩ := SimpleGraph.is3Clique_iff.mp t.2
  have h1 := (circulant12Int_adj_iff a b).mp hab
  have h2 := (circulant12Int_adj_iff a c).mp hac
  have h3 := (circulant12Int_adj_iff b c).mp hbc
  let m : ℤ := min a (min b c)
  have hset : ({a, b, c} : Finset ℤ) = {m, m + 1, m + 2} := by
    ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  exact ⟨m, Subtype.ext (ht.trans hset)⟩

private theorem circulantIntTriangle_adj_succ {f : ℤ → ℂ}
    (hnc : ∀ n : ℤ, NonCollinear (f n) (f (n + 1))) (n : ℤ) :
    (nonCollinearTriangleGraph circulant12Int f).Adj
      (circulantIntTriangle n) (circulantIntTriangle (n + 1)) := by
  rw [nonCollinearTriangleGraph_adj_iff]
  refine ⟨?_, n + 1, by simp [circulantIntTriangle], n + 2, by simp [circulantIntTriangle],
    by simp [circulantIntTriangle], ?_,
    (circulant12Int_adj_iff _ _).mpr ⟨by omega, Or.inl (by omega)⟩, ?_⟩
  · intro heq
    have hmem : n ∈ (circulantIntTriangle (n + 1)).1 := by
      rw [← heq]; simp [circulantIntTriangle]
    simp only [circulantIntTriangle, Finset.mem_insert, Finset.mem_singleton] at hmem; omega
  · simp only [circulantIntTriangle, Finset.mem_insert, Finset.mem_singleton]; omega
  · simpa [add_assoc] using hnc (n + 1)

private theorem circulantIntTriangle_reachable {f : ℤ → ℂ}
    (hnc : ∀ n : ℤ, NonCollinear (f n) (f (n + 1))) (a b : ℤ) :
    (nonCollinearTriangleGraph circulant12Int f).Reachable
      (circulantIntTriangle a) (circulantIntTriangle b) := by
  have hstep : ∀ k : ℕ, ∀ x : ℤ,
      (nonCollinearTriangleGraph circulant12Int f).Reachable
        (circulantIntTriangle x) (circulantIntTriangle (x + k)) := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      have heq : x + ↑(k + 1) = x + ↑k + 1 := by push_cast; ring
      rw [heq]
      exact (ih x).trans (circulantIntTriangle_adj_succ hnc (x + k)).reachable
  by_cases hab : a ≤ b
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hab)
    have hb : b = a + k := by omega
    rw [hb]; exact hstep k a
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr (le_of_not_ge hab))
    have ha : a = b + k := by omega
    rw [ha]; exact (hstep k b).symm

/-- For the distance-2 circulant graph on `ℤ`, if every consecutive pair `(f n, f (n + 1))` is
non-collinear, then the auxiliary triangle graph `G_f` is connected. -/
theorem connected_nonCollinearTriangleGraph_circulant12Int {f : ℤ → ℂ}
    (hnc : ∀ n : ℤ, NonCollinear (f n) (f (n + 1))) :
    (nonCollinearTriangleGraph circulant12Int f).Connected := by
  have hne : Nonempty (Triangle circulant12Int) := ⟨circulantIntTriangle 0⟩
  refine ⟨fun t₁ t₂ ↦ ?_⟩
  obtain ⟨a, rfl⟩ := circulantIntTriangle_eq_any (t := t₁)
  obtain ⟨b, rfl⟩ := circulantIntTriangle_eq_any (t := t₂)
  exact circulantIntTriangle_reachable hnc a b

/-- Conjugate phase retrieval on the distance-2 circulant graph on `ℤ`: if every consecutive pair
`(f n, f (n + 1))` is non-collinear, then `f` is determined up to global phase and conjugation by
its vertex norms and edge difference norms on `circulant12Int`. -/
theorem conjugatePhaseEquiv_of_circulant12Int {f g : ℤ → ℂ}
    (hnc : ∀ n : ℤ, NonCollinear (f n) (f (n + 1)))
    (hnorm : ∀ n : ℤ, ‖f n‖ = ‖g n‖)
    (hdiff : ∀ {n m : ℤ}, circulant12Int.Adj n m → ‖f n - f m‖ = ‖g n - g m‖) :
    ConjugatePhaseEquiv f g := by
  refine conjugatePhaseEquiv_of_connected_nonCollinearTriangleGraph ?_
    (connected_nonCollinearTriangleGraph_circulant12Int hnc) hnorm hdiff
  intro n
  exact ⟨circulantIntTriangle n, by simp [circulantIntTriangle]⟩

/-! ### Distance-2 circulant graph on `ZMod N` -/

private theorem zmod_natCast_ne_zero {N k : ℕ} (hk1 : 1 ≤ k) (hk2 : k < N) :
    ((k : ℕ) : ZMod N) ≠ 0 := by
  have : NeZero N := ⟨by omega⟩
  intro h
  have := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt hk2, ZMod.val_zero] at this
  omega

private def circulantZModTriangle {N : ℕ} (hN : 3 ≤ N) (n : ZMod N) :
    Triangle (circulant12ZMod N) :=
  ⟨{n, n + 1, n + 2}, by
    rw [SimpleGraph.is3Clique_triple_iff,
      circulant12ZMod_adj_iff, circulant12ZMod_adj_iff, circulant12ZMod_adj_iff]
    have h1 : (1 : ZMod N) ≠ 0 := by
      simpa using zmod_natCast_ne_zero (N := N) (k := 1) (by omega) (by omega)
    have h2 : (2 : ZMod N) ≠ 0 := by
      simpa using zmod_natCast_ne_zero (N := N) (k := 2) (by omega) (by omega)
    refine ⟨⟨?_, Or.inl (by ring)⟩, ⟨?_, Or.inr (Or.inr (Or.inl (by ring)))⟩,
      ⟨?_, Or.inl (by ring)⟩⟩
    · intro h; apply h1; linear_combination -h
    · intro h; apply h2; linear_combination -h
    · intro h; apply h1; linear_combination -h⟩

private theorem circulantZModTriangle_adj_succ {N : ℕ} (hN : 4 ≤ N) {f : ZMod N → ℂ}
    (hnc : ∀ n : ZMod N, NonCollinear (f n) (f (n + 1))) (n : ZMod N) :
    (nonCollinearTriangleGraph (circulant12ZMod N) f).Adj
      (circulantZModTriangle (by omega) n) (circulantZModTriangle (by omega) (n + 1)) := by
  have h1 : (1 : ZMod N) ≠ 0 := by
    simpa using zmod_natCast_ne_zero (N := N) (k := 1) (by omega) (by omega)
  have h2 : (2 : ZMod N) ≠ 0 := by
    simpa using zmod_natCast_ne_zero (N := N) (k := 2) (by omega) (by omega)
  have h3 : (3 : ZMod N) ≠ 0 := by
    simpa using zmod_natCast_ne_zero (N := N) (k := 3) (by omega) (by omega)
  rw [nonCollinearTriangleGraph_adj_iff]
  refine ⟨?_, n + 1, by simp [circulantZModTriangle], n + 2, by simp [circulantZModTriangle],
    by simp [circulantZModTriangle], ?_,
    (circulant12ZMod_adj_iff N _ _).mpr ⟨?_, Or.inl (by ring)⟩, ?_⟩
  · intro heq
    have hmem : n ∈ (circulantZModTriangle (by omega) (n + 1)).1 := by
      rw [← heq]; simp [circulantZModTriangle]
    simp only [circulantZModTriangle, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h
    · apply h1; linear_combination -h
    · apply h2; linear_combination -h
    · apply h3; linear_combination -h
  · simp only [circulantZModTriangle, Finset.mem_insert, Finset.mem_singleton]
    right; left; ring
  · intro h; apply h1; linear_combination -h
  · have : n + 1 + 1 = n + 2 := by ring
    rw [← this]; exact hnc (n + 1)

private theorem circulantZModTriangle_reachable {N : ℕ} (hN : 4 ≤ N) {f : ZMod N → ℂ}
    (hnc : ∀ n : ZMod N, NonCollinear (f n) (f (n + 1))) (a b : ZMod N) :
    (nonCollinearTriangleGraph (circulant12ZMod N) f).Reachable
      (circulantZModTriangle (by omega) a) (circulantZModTriangle (by omega) b) := by
  have : NeZero N := ⟨by omega⟩
  have hstep : ∀ k : ℕ, ∀ x : ZMod N,
      (nonCollinearTriangleGraph (circulant12ZMod N) f).Reachable
        (circulantZModTriangle (by omega) x) (circulantZModTriangle (by omega) (x + k)) := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      have heq : x + ↑(k + 1) = x + ↑k + 1 := by push_cast; ring
      rw [heq]
      exact (ih x).trans (circulantZModTriangle_adj_succ hN hnc (x + k)).reachable
  have hb : b = a + ((b - a).val : ZMod N) := by rw [ZMod.natCast_zmod_val]; ring
  rw [hb]; exact hstep (b - a).val a

private theorem zmod_circulant_step_int {N : ℕ} (hN : 7 ≤ N) {d₁ d₂ : ℤ}
    (hd₁ : d₁ = 1 ∨ d₁ = -1 ∨ d₁ = 2 ∨ d₁ = -2)
    (hd₂ : d₂ = 1 ∨ d₂ = -1 ∨ d₂ = 2 ∨ d₂ = -2)
    (hdiff : (d₂ - d₁ : ZMod N) = 1 ∨ (d₂ - d₁ : ZMod N) = -1 ∨
      (d₂ - d₁ : ZMod N) = 2 ∨ (d₂ - d₁ : ZMod N) = -2) :
    d₂ - d₁ = 1 ∨ d₂ - d₁ = -1 ∨ d₂ - d₁ = 2 ∨ d₂ - d₁ = -2 := by
  have hcast : ∀ m : ℤ, -6 ≤ m → m ≤ 6 → ((m : ℤ) : ZMod N) = 0 → m = 0 := by
    intro m hm1 hm2 hm0
    have h1 : ∀ k : ℕ, 1 ≤ k → k ≤ 6 → ((k : ℤ) : ZMod N) ≠ 0 := fun k hk1 hk2 h ↦ by
      apply zmod_natCast_ne_zero (N := N) (k := k) hk1 (by omega); simpa using h
    by_cases h0 : m = 0
    · exact h0
    · exfalso
      by_cases hpos : 0 < m
      · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_lt hpos)
        exact h1 k (by omega) (by omega) hm0
      · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -m by omega)
        have hmk : m = -(k : ℤ) := by omega
        rw [hmk, Int.cast_neg, neg_eq_zero] at hm0
        exact h1 k (by omega) (by omega) hm0
  rcases hdiff with h | h | h | h
  · left; have h0 : ((d₂ - d₁ - 1 : ℤ) : ZMod N) = 0 := by push_cast; linear_combination h
    linarith [hcast (d₂ - d₁ - 1) (by omega) (by omega) h0]
  · right; left; have h0 : ((d₂ - d₁ + 1 : ℤ) : ZMod N) = 0 := by push_cast; linear_combination h
    linarith [hcast (d₂ - d₁ + 1) (by omega) (by omega) h0]
  · right; right; left
    have h0 : ((d₂ - d₁ - 2 : ℤ) : ZMod N) = 0 := by push_cast; linear_combination h
    linarith [hcast (d₂ - d₁ - 2) (by omega) (by omega) h0]
  · right; right; right
    have h0 : ((d₂ - d₁ + 2 : ℤ) : ZMod N) = 0 := by push_cast; linear_combination h
    linarith [hcast (d₂ - d₁ + 2) (by omega) (by omega) h0]

private theorem circulantZMod_triangle_classification {N : ℕ} (hN : 7 ≤ N)
    (t : Triangle (circulant12ZMod N)) :
    ∃ n : ZMod N, t = circulantZModTriangle (by omega) n := by
  obtain ⟨a, b, c, hab, hac, hbc, ht⟩ := SimpleGraph.is3Clique_iff.mp t.2
  have h1 := (circulant12ZMod_adj_iff N a b).mp hab
  have h2 := (circulant12ZMod_adj_iff N a c).mp hac
  have h3 := (circulant12ZMod_adj_iff N b c).mp hbc
  have hex : ∀ x : ZMod N,
      (x = 1 ∨ x = -1 ∨ x = 2 ∨ x = -2) →
      ∃ d : ℤ, (d = 1 ∨ d = -1 ∨ d = 2 ∨ d = -2) ∧ (d : ZMod N) = x := by
    rintro x (rfl | rfl | rfl | rfl)
    · exact ⟨1, Or.inl rfl, by norm_num⟩
    · exact ⟨-1, Or.inr (Or.inl rfl), by norm_num⟩
    · exact ⟨2, Or.inr (Or.inr (Or.inl rfl)), by norm_num⟩
    · exact ⟨-2, Or.inr (Or.inr (Or.inr rfl)), by norm_num⟩
  obtain ⟨d₁, hd₁, hba⟩ := hex (b - a) h1.2
  obtain ⟨d₂, hd₂, hca⟩ := hex (c - a) h2.2
  have hdiff : (d₂ - d₁ : ZMod N) = 1 ∨ (d₂ - d₁ : ZMod N) = -1 ∨
      (d₂ - d₁ : ZMod N) = 2 ∨ (d₂ - d₁ : ZMod N) = -2 := by
    have hcb_cast : (d₂ - d₁ : ZMod N) = c - b := by rw [hca, hba]; ring
    rw [hcb_cast]; exact h3.2
  have hstep := zmod_circulant_step_int hN hd₁ hd₂ hdiff
  let m : ℤ := min 0 (min d₁ d₂)
  have htriple : ({(0 : ℤ), d₁, d₂} : Finset ℤ) = {m, m + 1, m + 2} := by
    ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  refine ⟨a + (m : ZMod N), Subtype.ext ?_⟩
  rw [ht]
  have hb : b = a + (d₁ : ZMod N) := by linear_combination -hba
  have hc : c = a + (d₂ : ZMod N) := by linear_combination -hca
  have hcongr := congrArg (Finset.image (fun z : ℤ ↦ a + (z : ZMod N))) htriple
  simpa [circulantZModTriangle, hb, hc, add_assoc] using hcongr

private theorem circulantZMod_complete_of_le_five {N : ℕ} (hN : 1 ≤ N) (hN5 : N ≤ 5) :
    circulant12ZMod N = ⊤ := by
  have : NeZero N := ⟨by omega⟩
  ext u v
  simp only [circulant12ZMod_adj_iff, SimpleGraph.top_adj, and_iff_left_iff_imp]
  intro huv
  have hval : (v - u).val ≠ 0 := by
    intro h; apply huv
    have h0 : v - u = 0 := by rw [← ZMod.natCast_zmod_val (v - u), h, Nat.cast_zero]
    exact (sub_eq_zero.mp h0).symm
  have hlt : (v - u).val < N := ZMod.val_lt (v - u)
  have hcast : ((v - u).val : ZMod N) = v - u := ZMod.natCast_zmod_val (v - u)
  have hcases : (v - u).val = 1 ∨ (v - u).val = 2 ∨
      (v - u).val + 1 = N ∨ (v - u).val + 2 = N := by omega
  rcases hcases with h | h | h | h
  · left; rw [← hcast, h]; norm_num
  · right; right; left; rw [← hcast, h]; norm_num
  · right; left
    have hsum : ((v - u).val : ZMod N) + 1 = 0 := by
      calc
        ((v - u).val : ZMod N) + 1 = (((v - u).val + 1 : ℕ) : ZMod N) := by push_cast; rfl
        _ = (N : ZMod N) := by rw [h]
        _ = 0 := ZMod.natCast_self N
    rw [hcast] at hsum; linear_combination hsum
  · right; right; right
    have hsum : ((v - u).val : ZMod N) + 2 = 0 := by
      calc
        ((v - u).val : ZMod N) + 2 = (((v - u).val + 2 : ℕ) : ZMod N) := by push_cast; rfl
        _ = (N : ZMod N) := by rw [h]
        _ = 0 := ZMod.natCast_self N
    rw [hcast] at hsum; linear_combination hsum

private theorem circulantZMod_triangle_exists_consec_edge_four_five {N : ℕ}
    (hN : N = 4 ∨ N = 5) (t : Triangle (circulant12ZMod N)) :
    ∃ n : ZMod N, n ∈ t.1 ∧ n + 1 ∈ t.1 := by
  have : NeZero N := ⟨by omega⟩
  by_contra hno
  push Not at hno
  have hcard : t.1.card = 3 := t.2.card_eq
  let s' : Finset (ZMod N) := t.1.image (· + 1)
  have hdisj : Disjoint t.1 s' := by
    rw [Finset.disjoint_left]
    intro x hxt hxs
    obtain ⟨y, hyt, rfl⟩ := Finset.mem_image.mp hxs
    exact hno y hyt hxt
  have hcard_s' : s'.card = 3 := by
    rw [Finset.card_image_of_injective _ (add_left_injective 1), hcard]
  have hle : (t.1 ∪ s').card ≤ Fintype.card (ZMod N) := Finset.card_le_univ _
  rw [Finset.card_union_of_disjoint hdisj, hcard, hcard_s', ZMod.card] at hle
  omega

/-- For the distance-2 circulant graph on `ZMod N` with `N = 3, 4, 5` or `7 ≤ N`, if every
consecutive pair `(f n, f (n + 1))` is non-collinear, then the auxiliary triangle graph `G_f` is
connected. -/
theorem connected_nonCollinearTriangleGraph_circulant12ZMod {N : ℕ}
    (hN : N = 3 ∨ N = 4 ∨ N = 5 ∨ 7 ≤ N) {f : ZMod N → ℂ}
    (hnc : ∀ n : ZMod N, NonCollinear (f n) (f (n + 1))) :
    (nonCollinearTriangleGraph (circulant12ZMod N) f).Connected := by
  have hreach_four_five : ∀ h45 : N = 4 ∨ N = 5,
      (nonCollinearTriangleGraph (circulant12ZMod N) f).Connected := fun h45 ↦ by
    have hN4 : 4 ≤ N := by rcases h45 with rfl | rfl <;> omega
    have hne : Nonempty (Triangle (circulant12ZMod N)) :=
      ⟨circulantZModTriangle (by omega) 0⟩
    refine ⟨fun t₁ t₂ ↦ ?_⟩
    have hreach_base : ∀ t : Triangle (circulant12ZMod N),
        ∃ n : ZMod N, (nonCollinearTriangleGraph (circulant12ZMod N) f).Reachable
          t (circulantZModTriangle (by omega) n) := by
      intro t
      obtain ⟨n, hn, hn1⟩ := circulantZMod_triangle_exists_consec_edge_four_five h45 t
      refine ⟨n, ?_⟩
      by_cases heq : t = circulantZModTriangle (by omega) n
      · subst heq; exact SimpleGraph.Reachable.rfl
      · have h1 : (1 : ZMod N) ≠ 0 := by
          simpa using zmod_natCast_ne_zero (N := N) (k := 1) (by omega) (by omega)
        refine SimpleGraph.Adj.reachable ?_
        rw [nonCollinearTriangleGraph_adj_iff]
        refine ⟨heq, n, hn, n + 1, hn1,
          by simp [circulantZModTriangle], by simp [circulantZModTriangle],
          (circulant12ZMod_adj_iff N _ _).mpr ⟨fun h ↦ h1 (by linear_combination -h),
            Or.inl (by ring)⟩, hnc n⟩
    obtain ⟨n₁, h₁⟩ := hreach_base t₁
    obtain ⟨n₂, h₂⟩ := hreach_base t₂
    exact h₁.trans ((circulantZModTriangle_reachable hN4 hnc n₁ n₂).trans h₂.symm)
  rcases hN with rfl | h4 | h5 | h7
  · have hne : Nonempty (Triangle (circulant12ZMod 3)) :=
      ⟨circulantZModTriangle (by omega) 0⟩
    refine ⟨fun t₁ t₂ ↦ ?_⟩
    have huniv : ∀ t : Triangle (circulant12ZMod 3), t.1 = Finset.univ := fun t ↦
      Finset.eq_univ_of_card t.1 (by rw [t.2.card_eq, ZMod.card])
    have heq : t₁ = t₂ := Subtype.ext ((huniv t₁).trans (huniv t₂).symm)
    subst heq; exact SimpleGraph.Reachable.rfl
  · exact hreach_four_five (Or.inl h4)
  · exact hreach_four_five (Or.inr h5)
  · have hne : Nonempty (Triangle (circulant12ZMod N)) :=
      ⟨circulantZModTriangle (by omega) 0⟩
    refine ⟨fun t₁ t₂ ↦ ?_⟩
    obtain ⟨n₁, rfl⟩ := circulantZMod_triangle_classification h7 t₁
    obtain ⟨n₂, rfl⟩ := circulantZMod_triangle_classification h7 t₂
    exact circulantZModTriangle_reachable (by omega) hnc n₁ n₂

/-- Conjugate phase retrieval on the distance-2 circulant graph on `ZMod N` holds for every `N : ℕ`
(including `N = 0`, where `ZMod 0 = ℤ`, and `N = 6`, even though `G_f` can be disconnected when
`N = 6`) whenever every consecutive pair `(f n, f (n + 1))` is non-collinear. -/
theorem conjugatePhaseEquiv_of_circulant12ZMod {N : ℕ} {f g : ZMod N → ℂ}
    (hnc : ∀ n : ZMod N, NonCollinear (f n) (f (n + 1)))
    (hnorm : ∀ n : ZMod N, ‖f n‖ = ‖g n‖)
    (hdiff : ∀ {n m : ZMod N}, (circulant12ZMod N).Adj n m → ‖f n - f m‖ = ‖g n - g m‖) :
    ConjugatePhaseEquiv f g := by
  by_cases h0 : N = 0
  · subst h0
    exact conjugatePhaseEquiv_of_circulant12Int hnc hnorm hdiff
  · by_cases hle5 : N ≤ 5
    · refine conjugatePhaseEquiv_of_complete hnorm fun {n m} hnm ↦ ?_
      apply hdiff; rw [circulantZMod_complete_of_le_five (by omega) hle5]; exact hnm
    · by_cases h6 : N = 6
      · subst h6
        have hadj01 : (circulant12ZMod 6).Adj (0 : ZMod 6) 1 :=
          (circulant12ZMod_adj_iff 6 0 1).mpr ⟨by decide, Or.inl (by ring)⟩
        exact conjugatePhaseEquiv_of_triangle_cover_reachable
          (circulantZModTriangle (N := 6) (by omega) 0)
          (by simp [circulantZModTriangle]) (by simp [circulantZModTriangle]) hadj01 (hnc 0)
          (fun n ↦ ⟨circulantZModTriangle (N := 6) (by omega) n,
            by simp [circulantZModTriangle],
            circulantZModTriangle_reachable (N := 6) (by omega) hnc 0 n⟩)
          hnorm hdiff
      · refine conjugatePhaseEquiv_of_connected_nonCollinearTriangleGraph ?_
          (connected_nonCollinearTriangleGraph_circulant12ZMod
            (Or.inr (Or.inr (Or.inr (by omega)))) hnc) hnorm hdiff
        intro n
        exact ⟨circulantZModTriangle (by omega) n, by simp [circulantZModTriangle]⟩

/-! ### Counterexamples (`N = 6`, `N = 2`) and 8-Vertex Instances -/

private theorem altSignal_nonCollinear {N : ℕ} [NeZero N] (hEven : Even N) :
    let f : ZMod N → ℂ := fun n ↦ if n.val % 2 = 0 then (1 : ℂ) else Complex.I
    ∀ n : ZMod N, NonCollinear (f n) (f (n + 1)) := by
  intro f n
  rw [nonCollinear_iff_re_mul_im_ne]
  obtain ⟨k, hk⟩ := hEven
  have hN0 : N ≠ 0 := NeZero.ne N
  have hN1 : N ≠ 1 := by omega
  have hval : (n + 1).val = (n.val + 1) % N := by
    rw [ZMod.val_add, ZMod.val_one'' hN1]
  have hmod : (n + 1).val % 2 = (n.val + 1) % 2 := by
    rw [hval]
    exact Nat.mod_mod_of_dvd (n.val + 1) ⟨k, by omega⟩
  by_cases hp : n.val % 2 = 0
  · have hp1 : (n + 1).val % 2 ≠ 0 := by omega
    simp [f, hp, hp1]
  · have hp1 : (n + 1).val % 2 = 0 := by omega
    simp [f, hp, hp1]

/-- Counterexample for `N = 6` to triangle-graph connectivity on `circulant12ZMod 6`: on `ZMod 6`,
the alternating signal `f n = 1` (even `n.val`) and `f n = I` (odd `n.val`) satisfies
`NonCollinear (f n) (f (n + 1))` for every `n : ZMod 6`, yet the auxiliary triangle graph `G_f` of
`circulant12ZMod 6` is disconnected because the 3-clique `{0, 2, 4}` has only collinear edges and
is isolated from `{0, 1, 2}`. -/
theorem not_connected_nonCollinearTriangleGraph_circulant12ZMod_six :
    let f : ZMod 6 → ℂ := fun n ↦ if n.val % 2 = 0 then (1 : ℂ) else Complex.I
    (∀ n : ZMod 6, NonCollinear (f n) (f (n + 1))) ∧
    ¬ (nonCollinearTriangleGraph (circulant12ZMod 6) f).Connected := by
  intro f
  have hnc : ∀ n : ZMod 6, NonCollinear (f n) (f (n + 1)) :=
    altSignal_nonCollinear (N := 6) ⟨3, rfl⟩
  refine ⟨hnc, fun hconn ↦ ?_⟩
  let tEven : Triangle (circulant12ZMod 6) :=
    ⟨{0, 2, 4}, by
      rw [SimpleGraph.is3Clique_triple_iff,
        circulant12ZMod_adj_iff, circulant12ZMod_adj_iff, circulant12ZMod_adj_iff]
      refine ⟨⟨by decide, Or.inr (Or.inr (Or.inl (by decide)))⟩,
        ⟨by decide, Or.inr (Or.inr (Or.inr (by decide)))⟩,
        ⟨by decide, Or.inr (Or.inr (Or.inl (by decide)))⟩⟩⟩
  let tConsec : Triangle (circulant12ZMod 6) :=
    circulantZModTriangle (N := 6) (by omega) 0
  have hne : tEven ≠ tConsec := by
    intro heq
    have hmem : (4 : ZMod 6) ∈ tConsec.1 := by rw [← heq]; simp [tEven]
    simp only [tConsec, circulantZModTriangle, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h <;> exact absurd h (by decide)
  obtain ⟨w⟩ := hconn.preconnected tEven tConsec
  have hnil : ∀ {t : Triangle (circulant12ZMod 6)},
      (nonCollinearTriangleGraph (circulant12ZMod 6) f).Walk tEven t → tEven = t := by
    intro t wt
    cases wt with
    | nil => rfl
    | @cons _ b _ hab _ =>
      exfalso
      rw [nonCollinearTriangleGraph_adj_iff] at hab
      obtain ⟨_, u, hu, v, hv, _, _, _, hncuv⟩ := hab
      have hfeven : ∀ x ∈ tEven.1, f x = 1 := by
        intro x hx
        simp only [tEven, Finset.mem_insert, Finset.mem_singleton] at hx
        have hmod : x.val % 2 = 0 := by
          rcases hx with rfl | rfl | rfl <;> decide
        simp [f, hmod]
      exact (nonCollinear_iff _ _).mp hncuv (by simp [hfeven u hu, hfeven v hv])
  exact hne (hnil w)

/-- Hypothesis-sharpness check for 3-clique nonemptiness on `circulant12ZMod 2`: on `ZMod 2`, the
alternating signal `f 0 = 1`, `f 1 = Complex.I` satisfies `NonCollinear (f n) (f (n + 1))` for all
`n : ZMod 2`, while `ZMod 2` has fewer than `3` vertices so `circulant12ZMod 2` has no 3-cliques and
`G_f` has empty vertex set. -/
theorem not_connected_nonCollinearTriangleGraph_circulant12ZMod_two :
    let f : ZMod 2 → ℂ := fun n ↦ if n.val % 2 = 0 then (1 : ℂ) else Complex.I
    (∀ n : ZMod 2, NonCollinear (f n) (f (n + 1))) ∧
    ¬ (nonCollinearTriangleGraph (circulant12ZMod 2) f).Connected := by
  intro f
  refine ⟨altSignal_nonCollinear (N := 2) ⟨1, rfl⟩, fun hconn ↦ ?_⟩
  obtain ⟨t⟩ := hconn.nonempty
  have hcard : t.1.card = 3 := t.2.card_eq
  have hle : t.1.card ≤ Fintype.card (ZMod 2) := Finset.card_le_univ _
  rw [hcard, ZMod.card] at hle
  omega

/-- Concrete 8-vertex instance of the two-reference-vertex graph on `ZMod 8` with reference
vertices `3` and `4` and alternating signal `1` and `I`: `f 3` and `f 4` are non-collinear and the
auxiliary triangle graph is connected. -/
theorem example_twoReferenceGraph_zmod8 :
    let f : ZMod 8 → ℂ := fun n ↦ if n.val % 2 = 0 then (1 : ℂ) else Complex.I
    NonCollinear (f 3) (f 4) ∧
    (nonCollinearTriangleGraph (twoReferenceGraph (3 : ZMod 8) 4) f).Connected := by
  intro f
  have hnc : NonCollinear (f 3) (f 4) := by
    have h34 : (3 : ZMod 8) + 1 = 4 := by decide
    rw [← h34]
    exact altSignal_nonCollinear (N := 8) ⟨4, rfl⟩ 3
  refine ⟨hnc, connected_nonCollinearTriangleGraph_twoReferenceGraph (by decide) hnc ?_⟩
  exact ⟨0, by decide, by decide⟩

/-- Concrete 8-vertex instance of the distance-2 circulant graph on `ZMod 8` with alternating
signal `1` and `I`: every consecutive edge is non-collinear and the auxiliary triangle graph is
connected. -/
theorem example_circulant12ZMod_eight :
    let f : ZMod 8 → ℂ := fun n ↦ if n.val % 2 = 0 then (1 : ℂ) else Complex.I
    (∀ n : ZMod 8, NonCollinear (f n) (f (n + 1))) ∧
    (nonCollinearTriangleGraph (circulant12ZMod 8) f).Connected := by
  intro f
  have hnc : ∀ n : ZMod 8, NonCollinear (f n) (f (n + 1)) :=
    altSignal_nonCollinear (N := 8) ⟨4, rfl⟩
  exact ⟨hnc, connected_nonCollinearTriangleGraph_circulant12ZMod
    (Or.inr (Or.inr (Or.inr (by omega)))) hnc⟩

end Papers.arxiv_2507_22468

end
