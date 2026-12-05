module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Víctor Blanco, Miguel Martínez-Antón,
   "Optimal Mediated Graphs: The role of Combinatorics in Conic Optimization", arXiv:2502.03288,
   https://arxiv.org/abs/2502.03288. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_03288.PowersReznick
import Mathlib.NumberTheory.Real.Irrational

/-!
# Existence Bounds, Counterexamples, and Example 1.2 (`arXiv:2502.03288`, Section 1.2)

This module formalizes Section 1.2 of the paper (re-exporting Theorem 2 from `PowersReznick`):
- Binary support identities for $\Omega(n)$ (Definition 1.2).
- Three counterexamples refuting the literal statements of Lemma 1, Theorem 1, and Corollary 2
  (irrational barycentric coordinates, missing $|\Omega(2^{\lceil \log_2 S \rceil} - S)|$ term,
  and uncovered base points in $\mathcal{A} \setminus \bigcup_{b \in \mathcal{B}} \mathcal{A}(b)$).
- Sharp repaired Lemma 1 (Wang 2024, Corollary 28) via dyadic pairing, and the exact
  power-of-two special case.
- Sharp repaired Theorem 1 and Corollary 2 bounding minimal mediated graphs by `repNu A B`.
- Example 1.2 showing $\mathcal{M}_{\mathcal{A}}^{(2\mathbb{Z})^2}(\{(2,2)\}) = \emptyset$ for
  $\mathcal{A} = \{(0,0), (4,2), (2,4)\}$.
-/

public section

namespace Papers.arxiv_2502_03288

open Finset

/-! ### 1. Binary Support Lemmas (Definition 1.2) -/

private theorem sum_two_pow_filter_range {k n : ℕ} (hn : n < 2 ^ k) :
    ∑ i ∈ (Finset.range k).filter (fun i => n.testBit i), 2 ^ i = n := by
  induction k generalizing n with
  | zero =>
    have hn0 : n = 0 := by omega
    subst hn0; simp
  | succ k ih =>
    rw [Finset.sum_filter, Finset.sum_range_succ']
    have hdiv : n / 2 < 2 ^ k := by
      have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      omega
    have hrest :
        ∑ x ∈ Finset.range k, (if n.testBit (x + 1) = true then 2 ^ (x + 1) else 0) =
          2 * ∑ x ∈ Finset.range k, (if (n / 2).testBit x = true then 2 ^ x else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Nat.testBit_succ]
      split_ifs <;> ring
    rw [hrest, ← Finset.sum_filter, ih hdiv, Nat.testBit_zero]
    have hmod : (if decide (n % 2 = 1) = true then 2 ^ 0 else 0) = n % 2 := by
      by_cases h : n % 2 = 1
      · simp [h]
      · simp [h]; omega
    rw [hmod]
    omega

/-- The binary support $\Omega(n)$ reconstructs $n = \sum_{i \in \Omega(n)} 2^i$. -/
theorem sum_two_pow_binarySupport (n : ℕ) :
    ∑ i ∈ binarySupport n, 2 ^ i = n := by
  by_cases hn : n = 0
  · subst hn; simp
  · have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
    have heq : binarySupport n =
        (Finset.range (Nat.log 2 n + 1)).filter (fun i => n.testBit i) := by
      ext i
      rw [mem_binarySupport_iff, mem_filter, mem_range]
      constructor
      · intro h
        exact ⟨Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by norm_num)
          (Nat.ge_two_pow_of_testBit h)), h⟩
      · exact And.right
    rw [heq]
    exact sum_two_pow_filter_range hlt

/-- Every positive natural number has nonempty binary support. -/
theorem card_binarySupport_pos {n : ℕ} (hn : 0 < n) :
    0 < (binarySupport n).card := by
  by_contra h
  have h0 : (binarySupport n).card = 0 := by omega
  have hemp : binarySupport n = ∅ := Finset.card_eq_zero.mp h0
  have hsum := sum_two_pow_binarySupport n
  rw [hemp, Finset.sum_empty] at hsum
  omega

/-- The binary support of a power of two $2^k$ is $\{k\}$. -/
@[simp]
theorem binarySupport_two_pow (k : ℕ) :
    binarySupport (2 ^ k) = {k} := by
  ext i
  rw [mem_binarySupport_iff, mem_singleton, Nat.testBit_two_pow]
  simp [eq_comm]

/-! ### 2. Counterexamples to Literal Lemma 1, Theorem 1, and Corollary 2 -/

private theorem affineIndependent_pair_fin1 :
    let A : Finset (Fin 1 → ℝ) := {![(0 : ℝ)], ![1]}
    AffineIndependent ℝ (fun a : A => (a : Fin 1 → ℝ)) := by
  intro A
  rw [affineIndependent_iff]
  intro s w hw_sum hw_wsum a ha
  have h01 : (![(0 : ℝ)] : Fin 1 → ℝ) ≠ ![1] := by
    intro h
    have := congrFun h 0
    norm_num at this
  have h1 : ∀ x : A, x.1 = ![(0 : ℝ)] ∨ x.1 = ![1] := fun x => by
    have hx := x.2
    simp only [A, mem_insert, mem_singleton] at hx
    exact hx
  let p0 : A := ⟨![(0 : ℝ)], by simp [A]⟩
  let p1 : A := ⟨![(1 : ℝ)], by simp [A]⟩
  have hp01 : p0 ≠ p1 := fun h => h01 (congrArg Subtype.val h)
  have huniv : s ⊆ ({p0, p1} : Finset A) := by
    intro x _
    simp only [mem_insert, mem_singleton]
    rcases h1 x with hx | hx
    · left; exact Subtype.ext hx
    · right; exact Subtype.ext hx
  have hw0_at : (∑ x ∈ s, w x • (x : Fin 1 → ℝ)) 0 = 0 := by
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hw_wsum 0
  have hs_eq : s = ({p0, p1} : Finset A).filter (fun x => x ∈ s) := by
    ext x
    simp only [mem_filter]
    exact ⟨fun hx => ⟨huniv hx, hx⟩, And.right⟩
  have hsum_split : ∑ x ∈ s, w x =
      (if p0 ∈ s then w p0 else 0) + (if p1 ∈ s then w p1 else 0) := by
    conv_lhs => rw [hs_eq]
    rw [Finset.sum_filter, Finset.sum_pair hp01]
  have hval_split : (∑ x ∈ s, w x • (x : Fin 1 → ℝ)) 0 =
      (if p1 ∈ s then w p1 else 0) := by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    conv_lhs => rw [hs_eq]
    rw [Finset.sum_filter, Finset.sum_pair hp01]
    simp [p0, p1]
  rw [hval_split] at hw0_at
  rw [hsum_split, hw0_at, add_zero] at hw_sum
  rcases h1 a with ha0 | ha1
  · have : a = p0 := Subtype.ext ha0
    subst this
    simpa [ha] using hw_sum
  · have : a = p1 := Subtype.ext ha1
    subst this
    simpa [ha] using hw0_at

/-- Erratum 1 (irrationality obstruction): For $\mathcal{A} = \{0, 1\} \subset \mathbb{R}$ and
$b = \sqrt{2}/2 \in \mathrm{conv}(\mathcal{A})^\circ$, the family
$\mathcal{M}_{\mathcal{A}}^{\mathbb{R}}(\{b\})$ is empty because every vertex of an
$\mathcal{A}$-mediated graph must be a rational convex combination of $\mathcal{A}$. -/
theorem lemma1_irrational_counterexample :
    let A : Finset (Fin 1 → ℝ) := {![(0 : ℝ)], ![1]}
    let b : Fin 1 → ℝ := ![Real.sqrt 2 / 2]
    AffineIndependent ℝ (fun a : A => (a : Fin 1 → ℝ)) ∧
    inOpenSimplex A b ∧
    ∀ G : GeoDigraph 1, ¬ InMediatedFamily Set.univ A {b} G := by
  intro A b
  have h01 : (![(0 : ℝ)] : Fin 1 → ℝ) ≠ ![1] := by
    intro h; have := congrFun h 0; norm_num at this
  refine ⟨affineIndependent_pair_fin1, ?_, ?_⟩
  · rw [inOpenSimplex_iff]
    refine ⟨fun x => if x = ![1] then Real.sqrt 2 / 2 else 1 - Real.sqrt 2 / 2, ?_, ?_, ?_⟩
    · intro a ha
      have hsq_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      have hsq_lt : Real.sqrt 2 < 2 := by
        have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        nlinarith
      simp only [A, mem_insert, mem_singleton] at ha
      rcases ha with rfl | rfl
      · simp [h01]; linarith
      · simp
    · rw [Finset.sum_pair h01]
      simp [h01]
    · rw [Finset.sum_pair h01]
      ext i; fin_cases i
      simp [h01, b]
  · intro G hG
    have hG' := inMediatedFamily_iff.mp hG
    have hbV : b ∈ G.vertices := hG'.2 (mem_singleton_self b)
    have hrat := isMediatedGraph_vertex_isRationalConvexComb hG'.1 hbV
    rcases isRationalConvexComb_iff.mp hrat with ⟨s, hsum_ne, hcomb⟩
    rw [Finset.sum_pair h01] at hsum_ne
    rw [Finset.sum_pair h01, Finset.sum_pair h01] at hcomb
    have h0 := congrFun hcomb 0
    simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, Matrix.cons_val_zero, b] at h0
    have hdenom_ne : ((s ![0] + s ![1] : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hsum_ne
    have hsqrt_eq : Real.sqrt 2 = (((2 * s ![1] : ℕ) : ℚ) / ((s ![0] + s ![1] : ℕ) : ℚ) : ℝ) := by
      push_cast at h0 hdenom_ne ⊢
      field_simp [hdenom_ne]
      linarith
    exact irrational_sqrt_two ⟨((2 * s ![1] : ℕ) : ℚ) / ((s ![0] + s ![1] : ℕ) : ℚ),
      by simpa using hsqrt_eq.symm⟩

/-- Erratum 1 (missing $|\Omega(2^{\lceil \log_2 S \rceil} - S)|$ term): For
$\mathcal{A} = \{0, 1\} \subset \mathbb{R}$ and $b = 1/3$ with coprime weights $s = (2, 1)$,
the literal formula gives $\sum |\Omega(s_a)| + |\mathcal{A}| - 1 = 3$, whereas every
$G \in \mathcal{M}_{\mathcal{A}}^{\mathbb{R}}(\{b\})$ has $|V(G)| \ge 4$. -/
theorem lemma1_binary_support_counterexample :
    let A : Finset (Fin 1 → ℝ) := {![(0 : ℝ)], ![1]}
    let b : Fin 1 → ℝ := ![1 / 3]
    let s : (Fin 1 → ℝ) → ℕ := fun x => if x = ![0] then 2 else 1
    AffineIndependent ℝ (fun a : A => (a : Fin 1 → ℝ)) ∧
    inOpenSimplex A b ∧
    IsBarycentricIntWeights A b s ∧
    (∑ a ∈ A, (binarySupport (s a)).card) + A.card - 1 = 3 ∧
    ∀ G : GeoDigraph 1, InMediatedFamily Set.univ A {b} G → 4 ≤ G.vertices.card := by
  intro A b s
  have h01 : (![(0 : ℝ)] : Fin 1 → ℝ) ≠ ![1] := by
    intro h; have := congrFun h 0; norm_num at this
  have h0b : (![(0 : ℝ)] : Fin 1 → ℝ) ≠ b := by
    intro h; have := congrFun h 0; simp [b] at this
  have h1b : (![(1 : ℝ)] : Fin 1 → ℝ) ≠ b := by
    intro h; have := congrFun h 0; simp [b] at this
  refine ⟨affineIndependent_pair_fin1, ?_, ?_, ?_, ?_⟩
  · rw [inOpenSimplex_iff]
    refine ⟨fun x => if x = ![0] then 2 / 3 else 1 / 3, ?_, ?_, ?_⟩
    · intro a ha
      simp only [A, mem_insert, mem_singleton] at ha
      rcases ha with rfl | rfl
      · simp
      · simp [h01.symm]
    · rw [Finset.sum_pair h01]; simp [h01.symm]; norm_num
    · rw [Finset.sum_pair h01]; ext i; fin_cases i; simp [h01.symm, b]
  · rw [isBarycentricIntWeights_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro a ha
      simp only [A, mem_insert, mem_singleton] at ha
      rcases ha with rfl | rfl <;> simp [s, h01.symm]
    · simp only [A, Finset.gcd_insert, Finset.gcd_singleton, s, ↓reduceIte, h01.symm]
      rfl
    · rw [Finset.sum_pair h01, Finset.sum_pair h01]
      ext i; fin_cases i
      simp [s, h01.symm, b]; norm_num
  · rw [Finset.sum_pair h01, Finset.card_pair h01]
    have h2 : binarySupport 2 = {1} := by simpa using binarySupport_two_pow 1
    have h1 : binarySupport 1 = {0} := by simpa using binarySupport_two_pow 0
    simp [s, h01.symm, h2, h1]
  · intro G hG
    have hG' := inMediatedFamily_iff.mp hG
    have hmed := isMediatedGraph_iff.mp hG'.1
    have hsub3 : ({![(0 : ℝ)], ![1], b} : Finset (Fin 1 → ℝ)) ⊆ G.vertices := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact hmed.2.1 (by simp [A])
      · exact hmed.2.1 (by simp [A])
      · exact hG'.2 (mem_singleton_self b)
    have hcard3 : ({![(0 : ℝ)], ![1], b} : Finset (Fin 1 → ℝ)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [h1b]
      · simp [h01, h0b]
    by_contra hlt
    have hle3 : G.vertices.card ≤ 3 := by omega
    have hVeq : G.vertices = {![(0 : ℝ)], ![1], b} :=
      (Finset.eq_of_subset_of_card_le hsub3 (by omega)).symm
    have hb_sdiff : b ∈ G.vertices \ A := by
      rw [mem_sdiff]
      exact ⟨hG'.2 (mem_singleton_self b), by simp [A, h0b.symm, h1b.symm]⟩
    rcases (hmed.2.2 b hb_sdiff).1 with ⟨w, hw⟩
    have hw' : 2 • b - w ∈ G.outNeighbors b := (hmed.2.2 b hb_sdiff).2 w hw
    have hwV : w ∈ ({![(0 : ℝ)], ![1], b} : Finset (Fin 1 → ℝ)) :=
      hVeq ▸ G.outNeighbors_subset_vertices b hw
    have hw'V : 2 • b - w ∈ ({![(0 : ℝ)], ![1], b} : Finset (Fin 1 → ℝ)) :=
      hVeq ▸ G.outNeighbors_subset_vertices b hw'
    have hwb : w ≠ b := fun h => G.not_mem_outNeighbors_self b (h ▸ hw)
    simp only [mem_insert, mem_singleton] at hwV hw'V
    rcases hwV with rfl | rfl | rfl
    · rcases hw'V with h | h | h <;>
        (have h0 := congrFun h 0;
         simp only [Pi.sub_apply, two_nsmul, Pi.add_apply, Matrix.cons_val_zero, b] at h0;
         norm_num at h0)
    · rcases hw'V with h | h | h <;>
        (have h0 := congrFun h 0;
         simp only [Pi.sub_apply, two_nsmul, Pi.add_apply, Matrix.cons_val_zero, b] at h0;
         norm_num at h0)
    · exact hwb rfl

/-- Erratum 1 (uncovered base points in Theorem 1 / Corollary 2): For
$\mathcal{A} = \{(0,0), (1,0), (0,1)\}$ and $\mathcal{B} = \{(1/2, 0)\}$, the minimal simplex
$\mathcal{C} = \{(0,0), (1,0)\} \subsetneq \mathcal{A}$ has weights $s = (1, 1)$ with
power-of-two sum $S = 2$, so the literal formula gives $\nu_{\mathcal{A}}(\mathcal{B}) = 3$,
whereas every $G \in \mathcal{M}_{\mathcal{A}}^{\mathbb{R}^2}(\mathcal{B})$ must contain
$\mathcal{A} \cup \mathcal{B}$ and therefore satisfies $|V(G)| \ge 4$. -/
theorem theorem1_uncovered_base_counterexample :
    let A : Finset (Fin 2 → ℝ) := {pt2 0 0, pt2 1 0, pt2 0 1}
    let C : Finset (Fin 2 → ℝ) := {pt2 0 0, pt2 1 0}
    let B : Finset (Fin 2 → ℝ) := {pt2 (1 / 2) 0}
    let s : (Fin 2 → ℝ) → ℕ := fun _ => 1
    C ⊆ A ∧
    IsBarycentricIntWeights C (pt2 (1 / 2) 0) s ∧
    (∑ c ∈ C, s c) = 2 ^ 1 ∧
    (∑ c ∈ C, (binarySupport (s c)).card) + C.card - 1 = 3 ∧
    ∀ G : GeoDigraph 2, InMediatedFamily Set.univ A B G → 4 ≤ G.vertices.card := by
  intro A C B s
  have h01 : pt2 0 0 ≠ pt2 1 0 := by intro h; rw [pt2_eq_iff] at h; norm_num at h
  refine ⟨by intro x hx; simp only [C, A, mem_insert, mem_singleton] at hx ⊢; tauto,
    ?_, ?_, ?_, ?_⟩
  · rw [isBarycentricIntWeights_iff]
    refine ⟨fun _ _ => by norm_num [s], ?_, ?_⟩
    · simp [C, s]
    · rw [Finset.sum_pair h01, Finset.sum_pair h01]
      ext i; fin_cases i
      · simp [s, pt2_zero]; norm_num
      · simp [s, pt2_one]
  · rw [Finset.sum_pair h01]; norm_num [s]
  · rw [Finset.sum_pair h01, Finset.card_pair h01]
    have h1 : binarySupport 1 = {0} := by simpa using binarySupport_two_pow 0
    simp [s, h1]
  · intro G hG
    have hG' := inMediatedFamily_iff.mp hG
    have hmed := isMediatedGraph_iff.mp hG'.1
    have hsub : A ∪ B ⊆ G.vertices := Finset.union_subset hmed.2.1 hG'.2
    have hcard4 : (A ∪ B).card = 4 := by
      have hAB : A ∪ B = {pt2 0 0, pt2 1 0, pt2 0 1, pt2 (1 / 2) 0} := by
        ext x; simp [A, B]
      rw [hAB, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [pt2_eq_iff]
      · simp [pt2_eq_iff]
      · simp [pt2_eq_iff]
    calc
      4 = (A ∪ B).card := hcard4.symm
      _ ≤ G.vertices.card := Finset.card_le_card hsub

/-! ### 3. Sharp Repaired Lemma 1 (Wang 2024, Corollary 28) -/

/-- The sharp vertex-count upper bound for a single rational convex combination of $\mathcal{A}$
with weights $s$:
$|\Omega(\mathbf{s})| + |\Omega(2^{\lceil \log_2 S \rceil} - S)| + |\mathcal{A}| - 1$,
where $S = \sum_{a \in \mathcal{A}} s_a$. -/
def simplexVertexBound {d : ℕ} (A : Finset (Fin d → ℝ)) (s : (Fin d → ℝ) → ℕ) : ℕ :=
  (∑ a ∈ A, (binarySupport (s a)).card) +
  (binarySupport (2 ^ Nat.clog 2 (∑ a ∈ A, s a) - ∑ a ∈ A, s a)).card +
  A.card - 1

theorem simplexVertexBound_def {d : ℕ} (A : Finset (Fin d → ℝ)) (s : (Fin d → ℝ) → ℕ) :
    simplexVertexBound A s =
      (∑ a ∈ A, (binarySupport (s a)).card) +
      (binarySupport (2 ^ Nat.clog 2 (∑ a ∈ A, s a) - ∑ a ∈ A, s a)).card +
      A.card - 1 := by rfl

private theorem list_map_toList_sum {α β : Type*} [AddCommMonoid β] (s : Finset α) (f : α → β) :
    (s.toList.map f).sum = ∑ a ∈ s, f a := by
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
  rfl

private theorem list_sum_flatMap {α β : Type*} [AddCommMonoid β] (xs : List α) (f : α → List β) :
    (xs.flatMap f).sum = (xs.map fun x => (f x).sum).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons, List.sum_append, ih]

private noncomputable def listTargetWeight {d : ℕ} (L : List (ℕ × (Fin d → ℝ)))
    (b : Fin d → ℝ) : ℕ :=
  ((L.filter (fun p => decide (p.2 = b))).map (fun p => 2 ^ p.1)).sum

private theorem listTargetWeight_perm {d : ℕ} {L₁ L₂ : List (ℕ × (Fin d → ℝ))}
    (h : L₁.Perm L₂) (b : Fin d → ℝ) :
    listTargetWeight L₁ b = listTargetWeight L₂ b := by
  classical
  exact ((h.filter _).map _).sum_eq

private theorem listTargetWeight_cons {d : ℕ} (p : ℕ × (Fin d → ℝ))
    (L : List (ℕ × (Fin d → ℝ))) (b : Fin d → ℝ) :
    listTargetWeight (p :: L) b =
      (if p.2 = b then 2 ^ p.1 else 0) + listTargetWeight L b := by
  classical
  simp only [listTargetWeight, List.filter_cons]
  by_cases h : p.2 = b <;> simp [h]

private theorem exists_min_exp_pair {d : ℕ} (L : List (ℕ × (Fin d → ℝ))) {m : ℕ}
    (h2 : 2 ≤ L.length) (hsum : (L.map (fun p => 2 ^ p.1)).sum = 2 ^ m) :
    ∃ (i₀ : ℕ) (x y : Fin d → ℝ) (L' : List (ℕ × (Fin d → ℝ))),
      L.Perm ((i₀, x) :: (i₀, y) :: L') := by
  classical
  have hne : L.toFinset.Nonempty := by
    cases L with
    | nil => simp at h2
    | cons a _ => exact ⟨a, List.mem_toFinset.mpr List.mem_cons_self⟩
  obtain ⟨p, hp_mem, hp_min⟩ := Finset.exists_min_image L.toFinset Prod.fst hne
  have hpL : p ∈ L := List.mem_toFinset.mp hp_mem
  have hperm1 : L.Perm (p :: L.erase p) := List.perm_cons_erase hpL
  let R := L.erase p
  have hR_sum : 2 ^ p.1 + (R.map (fun q => 2 ^ q.1)).sum = 2 ^ m := by
    have h1 := (hperm1.map (fun q => 2 ^ q.1)).sum_eq
    simpa [R] using h1.symm.trans hsum
  have hR_len : 1 ≤ R.length := by
    have hlen := hperm1.length_eq
    simp only [List.length_cons] at hlen
    dsimp only [R]
    omega
  have hR_pos : 0 < (R.map (fun q => 2 ^ q.1)).sum := by
    cases hR : R with
    | nil => simp [hR] at hR_len
    | cons q qs =>
      simp only [List.map_cons, List.sum_cons]
      have : 0 < 2 ^ q.1 := Nat.two_pow_pos q.1
      omega
  have hi_lt : p.1 < m := by
    by_contra hge
    have hpow : 2 ^ m ≤ 2 ^ p.1 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hdvd_m : 2 ^ (p.1 + 1) ∣ 2 ^ m := Nat.pow_dvd_pow 2 (by omega)
  have hex_q : ∃ q ∈ R, q.1 = p.1 := by
    by_contra hno
    push Not at hno
    have hdvd_R : 2 ^ (p.1 + 1) ∣ (R.map (fun q => 2 ^ q.1)).sum := by
      refine List.dvd_sum fun k hk => ?_
      rcases List.mem_map.mp hk with ⟨q, hqR, rfl⟩
      have hqL : q ∈ L := List.mem_of_mem_erase hqR
      have hle : p.1 ≤ q.1 := hp_min q (List.mem_toFinset.mpr hqL)
      have hne_i : q.1 ≠ p.1 := hno q hqR
      exact Nat.pow_dvd_pow 2 (by omega)
    rw [← hR_sum] at hdvd_m
    have hdvd_p : 2 ^ (p.1 + 1) ∣ 2 ^ p.1 := (Nat.dvd_add_left hdvd_R).mp hdvd_m
    have hle := Nat.le_of_dvd (Nat.two_pow_pos p.1) hdvd_p
    have hlt : 2 ^ p.1 < 2 ^ (p.1 + 1) := by
      have : 2 ^ (p.1 + 1) = 2 * 2 ^ p.1 := by ring
      have : 0 < 2 ^ p.1 := Nat.two_pow_pos p.1
      omega
    omega
  rcases hex_q with ⟨q, hqR, hq1⟩
  have hperm2 : R.Perm (q :: R.erase q) := List.perm_cons_erase hqR
  have hperm : L.Perm (p :: q :: R.erase q) := hperm1.trans (List.Perm.cons p hperm2)
  refine ⟨p.1, p.2, q.2, R.erase q, ?_⟩
  have hp_eq : p = (p.1, p.2) := rfl
  have hq_eq : q = (p.1, q.2) := Prod.ext hq1 rfl
  simpa [← hp_eq, ← hq_eq] using hperm

/-- Dyadic pairing induction step: reduces a weighted list of length `k` down to a reduced mediated
graph whose vertex count satisfies `V.card ≤ budget - 1`. -/
private theorem dyadic_pairing_induction {d : ℕ} (A : Finset (Fin d → ℝ)) (b : Fin d → ℝ)
    (hbA : b ∉ A) (m budget : ℕ) :
    ∀ (k : ℕ) (L : List (ℕ × (Fin d → ℝ))) (V : Finset (Fin d → ℝ))
      (triples : List ((Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ))) (bDone : Bool),
      L.length = k →
      1 ≤ k →
      V = insert b A ∪ (triples.map Prod.fst).toFinset →
      (∀ t ∈ triples, t.1 ∉ A) →
      (triples.map Prod.fst).Nodup →
      (∀ t ∈ triples, t.2.1 ∈ V ∧ t.2.2 ∈ V) →
      (∀ t ∈ triples, t.2.1 + t.2.2 = 2 • t.1) →
      (∀ t ∈ triples, t.2.1 ≠ t.2.2) →
      (∀ p ∈ L, p.2 ∈ V) →
      (L.map (fun p => 2 ^ p.1)).sum = 2 ^ m →
      (L.map (fun p => (2 ^ p.1 : ℝ) • p.2)).sum = (2 ^ m : ℝ) • b →
      (bDone = true → b ∈ triples.map Prod.fst) →
      (bDone = false → b ∉ triples.map Prod.fst ∧ listTargetWeight L b < 2 ^ m) →
      V.card + k ≤ budget + (if bDone then 0 else 1) →
      ∃ G : GeoDigraph d, InReducedMediatedFamily Set.univ A {b} G ∧
        G.vertices.card ≤ budget - 1 := by
  classical
  intro k
  induction k with
  | zero => intro _ _ _ _ _ hk; omega
  | succ k ih =>
    intro L V triples bDone hlen _ hVeq hdisj hnodup hclosed hmid hdist hLmem hLsum hLvec
      hbt hbf hcard
    by_cases hk0 : k = 0
    · subst hk0
      rcases List.length_eq_one_iff.mp hlen with ⟨⟨i, x⟩, rfl⟩
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hLsum hLvec
      have hx_eq : x = b := by
        have hpow_eq : (2 ^ i : ℝ) = (2 ^ m : ℝ) := by exact_mod_cast hLsum
        rw [hpow_eq] at hLvec
        have hpos : (2 ^ m : ℝ) ≠ 0 := by positivity
        exact smul_right_injective (Fin d → ℝ) hpos hLvec
      subst x
      have hbDone_true : bDone = true := by
        cases hbd : bDone with
        | true => rfl
        | false =>
          have hlt := (hbf hbd).2
          have hwt : listTargetWeight [(i, b)] b = 2 ^ m := by
            simp [listTargetWeight, hLsum]
          omega
      have hb_in_t : b ∈ triples.map Prod.fst := hbt hbDone_true
      have hV_no_b : V = A ∪ (triples.map Prod.fst).toFinset := by
        rw [hVeq]
        ext z
        simp only [mem_union, mem_insert, List.mem_toFinset]
        constructor
        · rintro ((rfl | hA) | ht)
          · exact Or.inr hb_in_t
          · exact Or.inl hA
          · exact Or.inr ht
        · rintro (hA | ht)
          · exact Or.inl (Or.inr hA)
          · exact Or.inr ht
      have hclosed' : ∀ t ∈ triples,
          t.2.1 ∈ A ∪ (triples.map Prod.fst).toFinset ∧
          t.2.2 ∈ A ∪ (triples.map Prod.fst).toFinset := by
        intro t ht
        rw [← hV_no_b]
        exact hclosed t ht
      have hloopless : ∀ t ∈ triples, t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 := by
        intro t ht
        have hm := hmid t ht
        have hd := hdist t ht
        constructor
        · intro heq
          apply hd
          ext j
          have hj := congrFun hm j
          have hej := congrFun heq j
          simp only [Pi.add_apply, two_nsmul] at hj
          linarith
        · intro heq
          apply hd
          ext j
          have hj := congrFun hm j
          have hej := congrFun heq j
          simp only [Pi.add_apply, two_nsmul] at hj
          linarith
      refine ⟨mkReducedGeoDigraph A triples hclosed' hloopless, ?_, ?_⟩
      · rw [inReducedMediatedFamily_iff]
        refine ⟨mkReducedGeoDigraph_isReducedMediatedGraph A triples hclosed' hloopless
          (fun _ _ => trivial) (fun _ _ => trivial) hdisj hnodup hmid hdist, ?_⟩
        rw [mkReducedGeoDigraph_vertices, ← hV_no_b, Finset.singleton_subset_iff, hVeq]
        exact mem_union_left _ (mem_insert_self b A)
      · rw [mkReducedGeoDigraph_vertices, ← hV_no_b]
        simp only [hbDone_true, ↓reduceIte, add_zero] at hcard
        omega
    · have h2 : 2 ≤ L.length := by omega
      obtain ⟨i₀, x, y, L', hperm⟩ := exists_min_exp_pair L h2 hLsum
      let v : Fin d → ℝ := (1 / 2 : ℝ) • (x + y)
      let Lnext : List (ℕ × (Fin d → ℝ)) := (i₀ + 1, v) :: L'
      have hLnext_len : Lnext.length = k := by
        have hp := hperm.length_eq
        simp only [List.length_cons] at hp
        simp only [Lnext, List.length_cons]
        omega
      have hLnext_sum : (Lnext.map (fun p => 2 ^ p.1)).sum = 2 ^ m := by
        have hp := (hperm.map (fun p => 2 ^ p.1)).sum_eq
        rw [hp] at hLsum
        simp only [List.map_cons, List.sum_cons] at hLsum
        have hpow : 2 ^ (i₀ + 1) = 2 ^ i₀ + 2 ^ i₀ := by ring
        simp only [Lnext, List.map_cons, List.sum_cons]
        rw [hpow]
        omega
      have hLnext_vec : (Lnext.map (fun p => (2 ^ p.1 : ℝ) • p.2)).sum = (2 ^ m : ℝ) • b := by
        have hp := (hperm.map (fun p => (2 ^ p.1 : ℝ) • p.2)).sum_eq
        rw [hp] at hLvec
        simp only [List.map_cons, List.sum_cons] at hLvec
        simp only [Lnext, List.map_cons, List.sum_cons]
        rw [← hLvec]
        ext j
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, v, pow_succ]
        ring
      have hxV : x ∈ V := hLmem (i₀, x) (hperm.mem_iff.mpr List.mem_cons_self)
      have hyV : y ∈ V :=
        hLmem (i₀, y) (hperm.mem_iff.mpr (List.mem_cons_of_mem _ List.mem_cons_self))
      have hL'mem : ∀ p ∈ L', p.2 ∈ V := fun p hp =>
        hLmem p (hperm.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp)))
      have hwt_perm : listTargetWeight L b =
          (if x = b then 2 ^ i₀ else 0) + (if y = b then 2 ^ i₀ else 0) +
            listTargetWeight L' b := by
        rw [listTargetWeight_perm hperm b, listTargetWeight_cons, listTargetWeight_cons]
        dsimp only
        omega
      by_cases hxy : x = y
      · subst y
        have hv_eq : v = x := by
          ext j; simp only [v, Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
        refine ih Lnext V triples bDone hLnext_len (by omega) hVeq hdisj hnodup hclosed hmid
          hdist ?_ hLnext_sum hLnext_vec hbt ?_ (by omega)
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hp'
          · simpa [hv_eq] using hxV
          · exact hL'mem p hp'
        · intro hbf'
          refine ⟨(hbf hbf').1, ?_⟩
          have hlt := (hbf hbf').2
          simp only [Lnext]
          rw [listTargetWeight_cons]
          dsimp only
          rw [hv_eq]
          rw [hwt_perm] at hlt
          split_ifs at hlt ⊢
          · have : 2 ^ (i₀ + 1) = 2 ^ i₀ + 2 ^ i₀ := by ring
            omega
          · omega
      · have hmid_v : x + y = 2 • v := by
          ext j; simp only [v, Pi.add_apply, Pi.smul_apply, smul_eq_mul, two_nsmul]; ring
        by_cases hvV : v ∈ V
        · by_cases hvb : v = b ∧ bDone = false
          · rcases hvb with ⟨hvb_eq, hbd_false⟩
            subst hvb_eq
            let triples' := (v, x, y) :: triples
            refine ih Lnext V triples' true hLnext_len (by omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_
              hLnext_sum hLnext_vec ?_ (by intro h; cases h) ?_
            · rw [hVeq]
              ext z
              simp only [triples', List.map_cons, List.toFinset_cons, mem_union, mem_insert]
              tauto
            · intro t ht
              rcases List.mem_cons.mp ht with rfl | ht'
              · exact hbA
              · exact hdisj t ht'
            · simp only [triples', List.map_cons, List.nodup_cons]
              exact ⟨(hbf hbd_false).1, hnodup⟩
            · intro t ht
              rcases List.mem_cons.mp ht with rfl | ht'
              · exact ⟨hxV, hyV⟩
              · exact hclosed t ht'
            · intro t ht
              rcases List.mem_cons.mp ht with rfl | ht'
              · exact hmid_v
              · exact hmid t ht'
            · intro t ht
              rcases List.mem_cons.mp ht with rfl | ht'
              · exact hxy
              · exact hdist t ht'
            · intro p hp
              rcases List.mem_cons.mp hp with rfl | hp'
              · exact hvV
              · exact hL'mem p hp'
            · intro _
              exact List.mem_cons_self
            · simp only [hbd_false, Bool.false_eq_true, ↓reduceIte] at hcard
              simp only [↓reduceIte, add_zero]
              omega
          · refine ih Lnext V triples bDone hLnext_len (by omega) hVeq hdisj hnodup hclosed
              hmid hdist ?_ hLnext_sum hLnext_vec hbt ?_ (by omega)
            · intro p hp
              rcases List.mem_cons.mp hp with rfl | hp'
              · exact hvV
              · exact hL'mem p hp'
            · intro hbd_false
              have hv_ne_b : v ≠ b := fun h => hvb ⟨h, hbd_false⟩
              refine ⟨(hbf hbd_false).1, ?_⟩
              have hlt := (hbf hbd_false).2
              simp only [Lnext]
              rw [listTargetWeight_cons]
              dsimp only
              rw [ite_eq_right_iff.mpr fun h => absurd h hv_ne_b, zero_add]
              rw [hwt_perm] at hlt
              omega
        · let V' := insert v V
          let triples' := (v, x, y) :: triples
          have hv_notA : v ∉ A := fun h => hvV (hVeq ▸ mem_union_left _ (mem_insert_of_mem h))
          have hv_ne_b : v ≠ b := fun h => hvV (hVeq ▸ mem_union_left _ (h ▸ mem_insert_self b A))
          have hv_not_t : v ∉ triples.map Prod.fst := fun h =>
            hvV (hVeq ▸ mem_union_right _ (List.mem_toFinset.mpr h))
          have hcard' : V'.card = V.card + 1 := Finset.card_insert_of_notMem hvV
          refine ih Lnext V' triples' bDone hLnext_len (by omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_
            hLnext_sum hLnext_vec ?_ ?_ (by omega)
          · simp only [V', triples', List.map_cons, List.toFinset_cons, hVeq]
            ext z; simp only [mem_insert, mem_union]; tauto
          · intro t ht
            rcases List.mem_cons.mp ht with rfl | ht'
            · exact hv_notA
            · exact hdisj t ht'
          · simp only [triples', List.map_cons, List.nodup_cons]
            exact ⟨hv_not_t, hnodup⟩
          · intro t ht
            rcases List.mem_cons.mp ht with rfl | ht'
            · exact ⟨mem_insert_of_mem hxV, mem_insert_of_mem hyV⟩
            · exact ⟨mem_insert_of_mem (hclosed t ht').1, mem_insert_of_mem (hclosed t ht').2⟩
          · intro t ht
            rcases List.mem_cons.mp ht with rfl | ht'
            · exact hmid_v
            · exact hmid t ht'
          · intro t ht
            rcases List.mem_cons.mp ht with rfl | ht'
            · exact hxy
            · exact hdist t ht'
          · intro p hp
            rcases List.mem_cons.mp hp with rfl | hp'
            · exact mem_insert_self v V
            · exact mem_insert_of_mem (hL'mem p hp')
          · intro hbt'
            exact List.mem_cons_of_mem _ (hbt hbt')
          · intro hbd_false
            refine ⟨?_, ?_⟩
            · simp only [triples', List.map_cons, List.mem_cons, not_or]
              exact ⟨hv_ne_b.symm, (hbf hbd_false).1⟩
            · have hlt := (hbf hbd_false).2
              simp only [Lnext]
              rw [listTargetWeight_cons]
              dsimp only
              rw [ite_eq_right_iff.mpr fun h => absurd h hv_ne_b, zero_add]
              rw [hwt_perm] at hlt
              omega

/-- Sharp repaired Lemma 1 (Wang 2024, Corollary 28): If $b$ is a positive integer convex
combination of a nonempty finite set $\mathcal{A} \subset \mathbb{R}^d$ with weights
$s_a > 0$, then there exists a reduced $\mathcal{A}$-mediated graph $G$ containing $b$ with
$|V(G)| \le \sum_{a \in \mathcal{A}} |\Omega(s_a)| +
|\Omega(2^{\lceil \log_2 S \rceil} - S)| + |\mathcal{A}| - 1$, where
$S = \sum_{a \in \mathcal{A}} s_a$. -/
theorem exists_reducedMediatedGraph_simplex_bound {d : ℕ} (A : Finset (Fin d → ℝ))
    (b : Fin d → ℝ) (s : (Fin d → ℝ) → ℕ)
    (hAne : A.Nonempty) (hs_pos : ∀ a ∈ A, 0 < s a)
    (hbary : (∑ a ∈ A, (s a : ℝ)) • b = ∑ a ∈ A, (s a : ℝ) • a) :
    ∃ G : GeoDigraph d,
      InReducedMediatedFamily Set.univ A {b} G ∧
      G.vertices.card ≤ simplexVertexBound A s := by
  classical
  by_cases hbA : b ∈ A
  · refine ⟨edgelessGraph A, ?_, ?_⟩
    · rw [inReducedMediatedFamily_iff]
      refine ⟨edgelessGraph_isReducedMediatedGraph (Set.subset_univ _), ?_⟩
      rw [edgelessGraph_vertices, Finset.singleton_subset_iff]
      exact hbA
    · rw [edgelessGraph_vertices, simplexVertexBound_def]
      have hge : A.card ≤ ∑ a ∈ A, (binarySupport (s a)).card := by
        calc
          A.card = ∑ _a ∈ A, 1 := by simp
          _ ≤ ∑ a ∈ A, (binarySupport (s a)).card :=
            Finset.sum_le_sum fun a ha => card_binarySupport_pos (hs_pos a ha)
      have hpos : 1 ≤ A.card := Finset.one_le_card.mpr hAne
      omega
  · let S : ℕ := ∑ a ∈ A, s a
    have hS_pos : 0 < S :=
      Finset.sum_pos (fun a ha => hs_pos a ha) hAne
    let m : ℕ := Nat.clog 2 S
    have hS_le : S ≤ 2 ^ m := Nat.le_pow_clog (by norm_num) S
    let r : ℕ := 2 ^ m - S
    let L_A : List (ℕ × (Fin d → ℝ)) :=
      A.toList.flatMap fun a => (binarySupport (s a)).toList.map fun i => (i, a)
    let L_r : List (ℕ × (Fin d → ℝ)) :=
      (binarySupport r).toList.map fun j => (j, b)
    let L₀ := L_A ++ L_r
    have hLA_len : L_A.length = ∑ a ∈ A, (binarySupport (s a)).card := by
      simp only [L_A, List.length_flatMap, List.length_map, Finset.length_toList]
      exact list_map_toList_sum A (fun a => (binarySupport (s a)).card)
    have hLr_len : L_r.length = (binarySupport r).card := by
      simp [L_r]
    have hL0_len : L₀.length =
        (∑ a ∈ A, (binarySupport (s a)).card) + (binarySupport r).card := by
      rw [List.length_append, hLA_len, hLr_len]
    have hLA_sum : (L_A.map (fun p => 2 ^ p.1)).sum = S := by
      simp only [L_A, List.map_flatMap, List.map_map, Function.comp_def]
      rw [list_sum_flatMap]
      have hinner : ∀ a ∈ A.toList,
          ((binarySupport (s a)).toList.map (fun i => 2 ^ i)).sum = s a := fun a _ => by
        rw [list_map_toList_sum, sum_two_pow_binarySupport]
      rw [List.map_congr_left hinner, list_map_toList_sum]
    have hLr_sum : (L_r.map (fun p => 2 ^ p.1)).sum = r := by
      simp only [L_r, List.map_map, Function.comp_def]
      rw [list_map_toList_sum, sum_two_pow_binarySupport]
    have hL0_sum : (L₀.map (fun p => 2 ^ p.1)).sum = 2 ^ m := by
      rw [List.map_append, List.sum_append, hLA_sum, hLr_sum]
      omega
    have hLA_vec : (L_A.map (fun p => (2 ^ p.1 : ℝ) • p.2)).sum = ∑ a ∈ A, (s a : ℝ) • a := by
      simp only [L_A, List.map_flatMap, List.map_map, Function.comp_def]
      rw [list_sum_flatMap]
      have hinner : ∀ a ∈ A.toList,
          ((binarySupport (s a)).toList.map (fun i => (2 ^ i : ℝ) • a)).sum = (s a : ℝ) • a := by
        intro a _
        rw [list_map_toList_sum, ← Finset.sum_smul]
        have hcast : ∑ i ∈ binarySupport (s a), (2 ^ i : ℝ) = (s a : ℝ) := by
          exact_mod_cast sum_two_pow_binarySupport (s a)
        rw [hcast]
      rw [List.map_congr_left hinner, list_map_toList_sum]
    have hLr_vec : (L_r.map (fun p => (2 ^ p.1 : ℝ) • p.2)).sum = (r : ℝ) • b := by
      simp only [L_r, List.map_map, Function.comp_def]
      rw [list_map_toList_sum, ← Finset.sum_smul]
      have hcast : ∑ j ∈ binarySupport r, (2 ^ j : ℝ) = (r : ℝ) := by
        exact_mod_cast sum_two_pow_binarySupport r
      rw [hcast]
    have hL0_vec : (L₀.map (fun p => (2 ^ p.1 : ℝ) • p.2)).sum = (2 ^ m : ℝ) • b := by
      rw [List.map_append, List.sum_append, hLA_vec, hLr_vec, ← hbary, ← add_smul]
      have hSr : (∑ a ∈ A, (s a : ℝ)) + (r : ℝ) = (2 ^ m : ℝ) := by
        have hnat : S + r = 2 ^ m := by omega
        have hcast : (S : ℝ) + (r : ℝ) = (2 ^ m : ℝ) := by exact_mod_cast hnat
        simpa [S] using hcast
      rw [hSr]
    have hL0_mem : ∀ p ∈ L₀, p.2 ∈ insert b A := by
      intro p hp
      rcases List.mem_append.mp hp with hpA | hpR
      · rcases List.mem_flatMap.mp hpA with ⟨a, ha, hpi⟩
        rcases List.mem_map.mp hpi with ⟨i, _, rfl⟩
        exact mem_insert_of_mem (Finset.mem_toList.mp ha)
      · rcases List.mem_map.mp hpR with ⟨j, _, rfl⟩
        exact mem_insert_self b A
    have hL0_wt : listTargetWeight L₀ b = r := by
      have hLA_flt : L_A.filter (fun p => decide (p.2 = b)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro p hp
        rcases List.mem_flatMap.mp hp with ⟨a, ha, hpi⟩
        rcases List.mem_map.mp hpi with ⟨i, _, rfl⟩
        simp only [decide_eq_true_eq]
        exact fun h => hbA (h ▸ Finset.mem_toList.mp ha)
      have hLr_flt : L_r.filter (fun p => decide (p.2 = b)) = L_r := by
        rw [List.filter_eq_self]
        intro p hp
        rcases List.mem_map.mp hp with ⟨j, _, rfl⟩
        simp
      simp only [listTargetWeight, L₀, List.filter_append, hLA_flt, hLr_flt, List.nil_append]
      exact hLr_sum
    have hL0_pos : 1 ≤ L₀.length := by
      have : 1 ≤ ∑ a ∈ A, (binarySupport (s a)).card := by
        rcases hAne with ⟨a₀, ha₀⟩
        calc
          1 ≤ (binarySupport (s a₀)).card := card_binarySupport_pos (hs_pos a₀ ha₀)
          _ ≤ ∑ a ∈ A, (binarySupport (s a)).card :=
            Finset.single_le_sum (f := fun a => (binarySupport (s a)).card)
              (fun _ _ => Nat.zero_le _) ha₀
      omega
    have hres := dyadic_pairing_induction A b hbA m (L₀.length + A.card) L₀.length L₀
      (insert b A) [] false rfl hL0_pos (by simp) (by simp) (by simp) (by simp) (by simp)
      (by simp) hL0_mem hL0_sum hL0_vec (by intro h; cases h)
      (fun _ => ⟨by simp, by rw [hL0_wt]; omega⟩)
      (by rw [Finset.card_insert_of_notMem hbA]; simp; omega)
    rcases hres with ⟨G, hGfam, hGcard⟩
    refine ⟨G, hGfam, ?_⟩
    rw [simplexVertexBound_def]
    simpa [hL0_len, S, m, r] using hGcard

/-- Corollary of repaired Lemma 1 with `IsBarycentricIntWeights`. -/
theorem exists_reducedMediatedGraph_simplex_bound_of_barycentric {d : ℕ}
    (A : Finset (Fin d → ℝ)) (b : Fin d → ℝ) (s : (Fin d → ℝ) → ℕ)
    (hAne : A.Nonempty) (hbary : IsBarycentricIntWeights A b s) :
    ∃ G : GeoDigraph d,
      InReducedMediatedFamily Set.univ A {b} G ∧
      G.vertices.card ≤ simplexVertexBound A s :=
  exists_reducedMediatedGraph_simplex_bound A b s hAne
    (isBarycentricIntWeights_iff.mp hbary).1 (isBarycentricIntWeights_iff.mp hbary).2.2

/-- Exact power-of-two special case of Lemma 1: when $\sum_{a \in \mathcal{A}} s_a = 2^m$, the
correction term $\Omega(2^{\lceil \log_2 S \rceil} - S)$ vanishes and
$|V(G)| \le \sum_{a \in \mathcal{A}} |\Omega(s_a)| + |\mathcal{A}| - 1$. -/
theorem exists_reducedMediatedGraph_simplex_pow_two {d : ℕ} (A : Finset (Fin d → ℝ))
    (b : Fin d → ℝ) (s : (Fin d → ℝ) → ℕ) (m : ℕ)
    (hAne : A.Nonempty) (hs_pos : ∀ a ∈ A, 0 < s a)
    (hpow : ∑ a ∈ A, s a = 2 ^ m)
    (hbary : (∑ a ∈ A, (s a : ℝ)) • b = ∑ a ∈ A, (s a : ℝ) • a) :
    ∃ G : GeoDigraph d,
      InReducedMediatedFamily Set.univ A {b} G ∧
      G.vertices.card ≤ (∑ a ∈ A, (binarySupport (s a)).card) + A.card - 1 := by
  obtain ⟨G, hGfam, hGcard⟩ := exists_reducedMediatedGraph_simplex_bound A b s hAne hs_pos hbary
  refine ⟨G, hGfam, ?_⟩
  rw [simplexVertexBound_def, hpow, Nat.clog_pow 2 m (by norm_num), Nat.sub_self,
    binarySupport_zero, Finset.card_empty, add_zero] at hGcard
  exact hGcard

/-! ### 4. Sharp Repaired Theorem 1 and Corollary 2 -/

/-- The sharp extra-vertex cost for realizing $b$ from a subset $\mathcal{C} \subseteq \mathcal{A}$
with positive integer weights $s$: the minimum of
$\sum_{c \in \mathcal{C}} |\Omega(s_c)| + |\Omega(2^{\lceil \log_2 S \rceil} - S)| - 1$. -/
noncomputable def repPointCost {d : ℕ} (A : Finset (Fin d → ℝ)) (b : Fin d → ℝ) : ℕ :=
  sInf { k : ℕ | ∃ (C : Finset (Fin d → ℝ)) (s : (Fin d → ℝ) → ℕ),
    C ⊆ A ∧ (∀ c ∈ C, 0 < s c) ∧ C.Nonempty ∧
    (∑ c ∈ C, (s c : ℝ)) • b = ∑ c ∈ C, (s c : ℝ) • c ∧
    k = (∑ c ∈ C, (binarySupport (s c)).card) +
        (binarySupport (2 ^ Nat.clog 2 (∑ c ∈ C, s c) - ∑ c ∈ C, s c)).card - 1 }

/-- The sharp repaired vertex upper bound $\nu_{\mathcal{A}}^{\mathrm{rep}}(\mathcal{B})$ for
Theorem 1 and Corollary 2: $|\mathcal{A}| + \sum_{b \in \mathcal{B}}
\mathrm{repPointCost}(A, b)$. -/
noncomputable def repNu {d : ℕ} (A B : Finset (Fin d → ℝ)) : ℕ :=
  A.card + ∑ b ∈ B, repPointCost A b

theorem repNu_def {d : ℕ} (A B : Finset (Fin d → ℝ)) :
    repNu A B = A.card + ∑ b ∈ B, repPointCost A b := by rfl

private theorem exists_single_mediated_cost {d : ℕ} (A : Finset (Fin d → ℝ)) {b : Fin d → ℝ}
    (hrat : IsRationalConvexComb A b) :
    ∃ (C : Finset (Fin d → ℝ)) (G : GeoDigraph d),
      C ⊆ A ∧
      InReducedMediatedFamily Set.univ C {b} G ∧
      (G.vertices \ A).card ≤ repPointCost A b := by
  classical
  rcases isRationalConvexComb_iff.mp hrat with ⟨s₀, hsum_ne, hcomb⟩
  let S_set : Set ℕ := { k : ℕ | ∃ (C : Finset (Fin d → ℝ)) (s : (Fin d → ℝ) → ℕ),
    C ⊆ A ∧ (∀ c ∈ C, 0 < s c) ∧ C.Nonempty ∧
    (∑ c ∈ C, (s c : ℝ)) • b = ∑ c ∈ C, (s c : ℝ) • c ∧
    k = (∑ c ∈ C, (binarySupport (s c)).card) +
        (binarySupport (2 ^ Nat.clog 2 (∑ c ∈ C, s c) - ∑ c ∈ C, s c)).card - 1 }
  have hS_ne : S_set.Nonempty := by
    let C₀ := A.filter (fun a => 0 < s₀ a)
    have hC₀_ne : C₀.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      apply hsum_ne
      refine Finset.sum_eq_zero fun a ha => ?_
      by_contra hne
      have hpos : 0 < s₀ a := Nat.pos_of_ne_zero hne
      have : a ∈ C₀ := mem_filter.mpr ⟨ha, hpos⟩
      rw [h] at this
      exact Finset.notMem_empty a this
    have hsum1 : ∑ c ∈ C₀, (s₀ c : ℝ) = ∑ a ∈ A, (s₀ a : ℝ) := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun a ha hnot => ?_
      simp only [C₀, mem_filter, not_and, not_lt, Nat.le_zero] at hnot
      simp [hnot ha]
    have hsum2 : ∑ c ∈ C₀, (s₀ c : ℝ) • c = ∑ a ∈ A, (s₀ a : ℝ) • a := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun a ha hnot => ?_
      simp only [C₀, mem_filter, not_and, not_lt, Nat.le_zero] at hnot
      simp [hnot ha]
    exact ⟨_, C₀, s₀, Finset.filter_subset _ _, fun c hc => (mem_filter.mp hc).2, hC₀_ne,
      by rw [hsum1, hsum2, hcomb], rfl⟩
  have hmem : repPointCost A b ∈ S_set := Nat.sInf_mem hS_ne
  rcases hmem with ⟨C, s, hCA, hs_pos, hCne, hbary, hk_eq⟩
  obtain ⟨G, hGfam, hGcard⟩ := exists_reducedMediatedGraph_simplex_bound C b s hCne hs_pos hbary
  refine ⟨C, G, hCA, hGfam, ?_⟩
  have hCV : C ⊆ G.vertices :=
    (isMediatedGraph_iff.mp (isReducedMediatedGraph_iff.mp
      (inReducedMediatedFamily_iff.mp hGfam).1).1).2.1
  have h1 : 1 ≤ ∑ c ∈ C, (binarySupport (s c)).card := by
    rcases hCne with ⟨c₀, hc₀⟩
    calc
      1 ≤ (binarySupport (s c₀)).card := card_binarySupport_pos (hs_pos c₀ hc₀)
      _ ≤ ∑ c ∈ C, (binarySupport (s c)).card :=
        Finset.single_le_sum (f := fun c => (binarySupport (s c)).card)
          (fun _ _ => Nat.zero_le _) hc₀
  have hbound : G.vertices.card ≤ C.card + repPointCost A b := by
    rw [simplexVertexBound_def] at hGcard
    omega
  have hsdiff_C : (G.vertices \ C).card ≤ repPointCost A b := by
    rw [Finset.card_sdiff_of_subset hCV]
    omega
  have hsub_sdiff : G.vertices \ A ⊆ G.vertices \ C :=
    Finset.sdiff_subset_sdiff Subset.rfl hCA
  exact (Finset.card_le_card hsub_sdiff).trans hsdiff_C

/-- Sharp repaired Theorem 1 (`theo:ub`): For finite sets
$\mathcal{A}, \mathcal{B} \subset \mathbb{R}^d$ such that every $b \in \mathcal{B}$ is a rational
convex combination of $\mathcal{A}$, there exists a reduced $\mathcal{A}$-mediated graph
$G \in \mathcal{M}_{\mathcal{A}}^{\mathbb{R}^d}(\mathcal{B})$ with
$|V(G)| \le \nu_{\mathcal{A}}^{\mathrm{rep}}(\mathcal{B})$. -/
theorem exists_reducedMediatedGraph_upperBound {d : ℕ} (A B : Finset (Fin d → ℝ))
    (hB : ∀ b ∈ B, IsRationalConvexComb A b) :
    ∃ G : GeoDigraph d,
      InReducedMediatedFamily Set.univ A B G ∧
      G.vertices.card ≤ repNu A B := by
  classical
  have hmed_exists : ∃ G : GeoDigraph d,
      InMediatedFamily Set.univ A B G ∧ G.vertices.card ≤ repNu A B := by
    induction B using Finset.induction with
    | empty =>
      refine ⟨edgelessGraph A, ?_, ?_⟩
      · rw [inMediatedFamily_iff]
        exact ⟨edgelessGraph_isMediatedGraph (Set.subset_univ _), Finset.empty_subset _⟩
      · simp [repNu_def]
    | @insert b B' hb_not ih =>
      obtain ⟨G', hG'fam, hG'card⟩ :=
        ih (fun x hx => hB x (mem_insert_of_mem hx))
      obtain ⟨C, Gb, hCA, hGbfam, hGbdiff⟩ :=
        exists_single_mediated_cost A (hB b (mem_insert_self b B'))
      have hG'med := (inMediatedFamily_iff.mp hG'fam).1
      have hGbmed := (isReducedMediatedGraph_iff.mp (inReducedMediatedFamily_iff.mp hGbfam).1).1
      have hunion_med : IsMediatedGraph Set.univ A (G'.union Gb) := by
        have h := isMediatedGraph_union hG'med hGbmed
        rwa [Finset.union_eq_left.mpr hCA] at h
      refine ⟨G'.union Gb, ?_, ?_⟩
      · rw [inMediatedFamily_iff]
        refine ⟨hunion_med, ?_⟩
        rw [GeoDigraph.union_vertices, Finset.insert_subset_iff]
        exact ⟨mem_union_right _ ((inReducedMediatedFamily_iff.mp hGbfam).2 (mem_singleton_self b)),
          (inMediatedFamily_iff.mp hG'fam).2.trans Finset.subset_union_left⟩
      · rw [GeoDigraph.union_vertices, repNu_def, Finset.sum_insert hb_not]
        have hAG' : A ⊆ G'.vertices := (isMediatedGraph_iff.mp hG'med).2.1
        have hunion_eq : G'.vertices ∪ Gb.vertices = G'.vertices ∪ (Gb.vertices \ A) := by
          ext x
          simp only [mem_union, mem_sdiff]
          constructor
          · rintro (h1 | h2)
            · exact Or.inl h1
            · by_cases hxA : x ∈ A
              · exact Or.inl (hAG' hxA)
              · exact Or.inr ⟨h2, hxA⟩
          · rintro (h1 | ⟨h2, _⟩)
            · exact Or.inl h1
            · exact Or.inr h2
        rw [hunion_eq]
        have hcard_le := Finset.card_union_le G'.vertices (Gb.vertices \ A)
        rw [repNu_def] at hG'card
        omega
  rcases hmed_exists with ⟨G, hGfam, hGcard⟩
  rcases exists_reduced_of_isMediatedGraph (inMediatedFamily_iff.mp hGfam).1 with
    ⟨G', hVeq, _, hred⟩
  refine ⟨G', ?_, by rw [hVeq]; exact hGcard⟩
  rw [inReducedMediatedFamily_iff]
  exact ⟨hred, hVeq ▸ (inMediatedFamily_iff.mp hGfam).2⟩

/-- Sharp repaired Corollary 2 (`coro:ub`): Every minimal $\mathcal{A}$-mediated graph for
$\mathcal{B}$ on $\mathbb{R}^d$ satisfies
$|V(G)| \le \nu_{\mathcal{A}}^{\mathrm{rep}}(\mathcal{B})$. -/
theorem minMediatedGraph_card_le_repNu {d : ℕ} {A B : Finset (Fin d → ℝ)} {G : GeoDigraph d}
    (hmin : IsMinMediatedGraph Set.univ A B G)
    (hB : ∀ b ∈ B, IsRationalConvexComb A b) :
    G.vertices.card ≤ repNu A B := by
  obtain ⟨G', hG'red, hG'card⟩ := exists_reducedMediatedGraph_upperBound A B hB
  have hG'fam : InMediatedFamily Set.univ A B G' := by
    rw [inMediatedFamily_iff]
    exact ⟨(isReducedMediatedGraph_iff.mp (inReducedMediatedFamily_iff.mp hG'red).1).1,
      (inReducedMediatedFamily_iff.mp hG'red).2⟩
  exact ((isMinMediatedGraph_iff.mp hmin).2 G' hG'fam).trans hG'card

/-- Reduced variant of Corollary 2: every minimal reduced $\mathcal{A}$-mediated graph for
$\mathcal{B}$ on $\mathbb{R}^d$ satisfies
$|V(G)| \le \nu_{\mathcal{A}}^{\mathrm{rep}}(\mathcal{B})$. -/
theorem minReducedMediatedGraph_card_le_repNu {d : ℕ} {A B : Finset (Fin d → ℝ)} {G : GeoDigraph d}
    (hmin : IsMinReducedMediatedGraph Set.univ A B G)
    (hB : ∀ b ∈ B, IsRationalConvexComb A b) :
    G.vertices.card ≤ repNu A B := by
  obtain ⟨G', hG'red, hG'card⟩ := exists_reducedMediatedGraph_upperBound A B hB
  exact ((isMinReducedMediatedGraph_iff.mp hmin).2 G' hG'red).trans hG'card

/-! ### 5. Example 1.2: Empty Mediated Family on $(2\mathbb{Z})^2$ -/

/-- The base set $\mathcal{A} = \{(0,0), (4,2), (2,4)\}$ of Example 1.2. -/
noncomputable def example2Base : Finset (Fin 2 → ℝ) :=
  {pt2 0 0, pt2 4 2, pt2 2 4}

/-- The interior even-lattice point $b = (2, 2)$ of Example 1.2. -/
def example2Point : Fin 2 → ℝ :=
  pt2 2 2

theorem example2Point_mem_evenIntLattice :
    example2Point ∈ evenIntLattice 2 := by
  rw [mem_evenIntLattice_iff]
  intro i
  fin_cases i
  · exact ⟨1, by simp [example2Point, pt2_zero]⟩
  · exact ⟨1, by simp [example2Point, pt2_one]⟩

theorem example2Point_mem_convexHull :
    example2Point ∈ convexHull ℝ (example2Base : Set (Fin 2 → ℝ)) := by
  classical
  rw [Finset.convexHull_eq]
  have hsum1 : ∑ _a ∈ example2Base, (1 / 3 : ℝ) = 1 := by
    have hcard : example2Base.card = 3 := by
      simp only [example2Base]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [pt2_eq_iff]
      · simp [pt2_eq_iff]
    rw [Finset.sum_const, hcard, nsmul_eq_mul]; norm_num
  refine ⟨fun _ => (1 / 3 : ℝ), fun _ _ => by norm_num, hsum1, ?_⟩
  rw [Finset.centerMass_eq_of_sum_1 _ _ hsum1]
  simp only [example2Base, id_eq]
  rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
  · ext i; fin_cases i
    · simp [example2Point, pt2_zero]; norm_num
    · simp [example2Point, pt2_one]; norm_num
  · simp [pt2_eq_iff]
  · simp [pt2_eq_iff]

/-- The intersection $\mathrm{conv}(\{(0,0),(4,2),(2,4)\}) \cap (2\mathbb{Z})^2$ consists solely
of the three vertices and $(2, 2)$. -/
theorem example2_convexHull_inter_evenIntLattice :
    ∀ v : Fin 2 → ℝ,
      v ∈ convexHull ℝ (example2Base : Set (Fin 2 → ℝ)) →
      v ∈ evenIntLattice 2 →
      v ∈ ({pt2 0 0, pt2 4 2, pt2 2 4, pt2 2 2} : Finset (Fin 2 → ℝ)) := by
  classical
  intro v hvConv hvEven
  rcases (mem_evenIntLattice_iff.mp hvEven) 0 with ⟨a, ha⟩
  rcases (mem_evenIntLattice_iff.mp hvEven) 1 with ⟨b, hb⟩
  rw [Finset.convexHull_eq] at hvConv
  rcases hvConv with ⟨w, hw0, hw1, rfl⟩
  rw [Finset.centerMass_eq_of_sum_1 _ _ hw1] at ha hb ⊢
  simp only [example2Base, id_eq] at hw0 hw1 ha hb ⊢
  have h12 : pt2 4 2 ≠ pt2 2 4 := by intro h; rw [pt2_eq_iff] at h; norm_num at h
  have h012 : pt2 0 0 ∉ ({pt2 4 2, pt2 2 4} : Finset (Fin 2 → ℝ)) := by simp [pt2_eq_iff]
  have hw0_0 : 0 ≤ w (pt2 0 0) := hw0 (pt2 0 0) (by simp)
  have hw0_1 : 0 ≤ w (pt2 4 2) := hw0 (pt2 4 2) (by simp)
  have hw0_2 : 0 ≤ w (pt2 2 4) := hw0 (pt2 2 4) (by simp)
  rw [Finset.sum_insert h012, Finset.sum_pair h12] at hw1 ha hb
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, pt2_zero, pt2_one] at ha hb
  have h2a_b : (0 : ℝ) ≤ 2 * (a : ℝ) - (b : ℝ) := by linarith
  have h2b_a : (0 : ℝ) ≤ 2 * (b : ℝ) - (a : ℝ) := by linarith
  have hab3 : (a : ℝ) + (b : ℝ) ≤ 3 := by linarith
  have h1 : 0 ≤ 2 * a - b := by exact_mod_cast h2a_b
  have h2 : 0 ≤ 2 * b - a := by exact_mod_cast h2b_a
  have h3 : a + b ≤ 3 := by exact_mod_cast hab3
  have hcases : (a = 0 ∧ b = 0) ∨ (a = 2 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 1 ∧ b = 1) := by
    omega
  have hv_eq : ∀ x y : ℝ,
      (∑ z ∈ ({pt2 0 0, pt2 4 2, pt2 2 4} : Finset (Fin 2 → ℝ)), w z • z) 0 = x →
      (∑ z ∈ ({pt2 0 0, pt2 4 2, pt2 2 4} : Finset (Fin 2 → ℝ)), w z • z) 1 = y →
      ∑ z ∈ ({pt2 0 0, pt2 4 2, pt2 2 4} : Finset (Fin 2 → ℝ)), w z • z = pt2 x y := by
    intro x y hx hy
    ext i
    fin_cases i
    · simpa [pt2_zero] using hx
    · simpa [pt2_one] using hy
  have hsum0 : (∑ z ∈ ({pt2 0 0, pt2 4 2, pt2 2 4} : Finset (Fin 2 → ℝ)), w z • z) 0 =
      2 * (a : ℝ) := by
    rw [Finset.sum_insert h012, Finset.sum_pair h12]
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul, pt2_zero] using ha
  have hsum1 : (∑ z ∈ ({pt2 0 0, pt2 4 2, pt2 2 4} : Finset (Fin 2 → ℝ)), w z • z) 1 =
      2 * (b : ℝ) := by
    rw [Finset.sum_insert h012, Finset.sum_pair h12]
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul, pt2_one] using hb
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [hv_eq 0 0 (by rw [hsum0]; norm_num) (by rw [hsum1]; norm_num)]; simp
  · rw [hv_eq 4 2 (by rw [hsum0]; norm_num) (by rw [hsum1]; norm_num)]; simp
  · rw [hv_eq 2 4 (by rw [hsum0]; norm_num) (by rw [hsum1]; norm_num)]; simp
  · rw [hv_eq 2 2 (by rw [hsum0]; norm_num) (by rw [hsum1]; norm_num)]; simp

/-- In any even-children mediated graph with base $\mathcal{A} = \{(0,0),(4,2),(2,4)\}$, every
even-lattice vertex belongs to $\mathcal{A}$ (so $(2,2)$ can never appear). -/
theorem example2_evenMediated_even_vertices_eq_base :
    ∀ G : GeoDigraph 2, IsEvenMediatedGraph example2Base G →
      ∀ v ∈ G.vertices, v ∈ evenIntLattice 2 → v ∈ example2Base := by
  intro G hG v hvV hvEven
  have hG' := isEvenMediatedGraph_iff.mp hG
  have hvConv := isMediatedGraph_vertices_subset_convexHull hG'.1 hvV
  have hmem := example2_convexHull_inter_evenIntLattice v hvConv hvEven
  simp only [mem_insert, mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl | rfl
  · simp [example2Base]
  · simp [example2Base]
  · simp [example2Base]
  · exfalso
    have hnotBase : pt2 2 2 ∉ example2Base := by simp [example2Base, pt2_eq_iff]
    have hsdiff : pt2 2 2 ∈ G.vertices \ example2Base := mem_sdiff.mpr ⟨hvV, hnotBase⟩
    have hmed := isMediatedGraph_iff.mp hG'.1
    rcases (hmed.2.2 (pt2 2 2) hsdiff).1 with ⟨w, hw⟩
    have hw' := (hmed.2.2 (pt2 2 2) hsdiff).2 w hw
    have hw_even := hG'.2 (pt2 2 2) hsdiff w hw
    have hw'_even := hG'.2 (pt2 2 2) hsdiff (2 • pt2 2 2 - w) hw'
    have hw_mem := example2_convexHull_inter_evenIntLattice w
      (isMediatedGraph_vertices_subset_convexHull hG'.1 (G.outNeighbors_subset_vertices _ hw))
      hw_even
    have hw'_mem := example2_convexHull_inter_evenIntLattice (2 • pt2 2 2 - w)
      (isMediatedGraph_vertices_subset_convexHull hG'.1 (G.outNeighbors_subset_vertices _ hw'))
      hw'_even
    have hw_ne : w ≠ pt2 2 2 := fun h => G.not_mem_outNeighbors_self _ (h ▸ hw)
    simp only [mem_insert, mem_singleton] at hw_mem hw'_mem
    rcases hw_mem with rfl | rfl | rfl | rfl
    · rcases hw'_mem with h | h | h | h <;>
        (have h0 := congrFun h 0; have h1 := congrFun h 1;
         simp only [Pi.sub_apply, two_nsmul, Pi.add_apply, pt2_zero, pt2_one] at h0 h1;
         linarith)
    · rcases hw'_mem with h | h | h | h <;>
        (have h0 := congrFun h 0; have h1 := congrFun h 1;
         simp only [Pi.sub_apply, two_nsmul, Pi.add_apply, pt2_zero, pt2_one] at h0 h1;
         linarith)
    · rcases hw'_mem with h | h | h | h <;>
        (have h0 := congrFun h 0; have h1 := congrFun h 1;
         simp only [Pi.sub_apply, two_nsmul, Pi.add_apply, pt2_zero, pt2_one] at h0 h1;
         linarith)
    · exact hw_ne rfl

/-- Example 1.2: For $\mathbb{M} = (2\mathbb{Z})^2$, $\mathcal{A} = \{(0,0),(4,2),(2,4)\}$, and
$b = (2, 2)$, the family $\mathcal{M}_{\mathcal{A}}^{(2\mathbb{Z})^2}(\{b\})$ is empty. -/
theorem example2_mediatedFamily_empty :
    ∀ G : GeoDigraph 2, ¬ InMediatedFamily (evenIntLattice 2) example2Base {example2Point} G := by
  intro G hG
  have hG' := inMediatedFamily_iff.mp hG
  have hEven : IsEvenMediatedGraph example2Base G := by
    rw [isEvenMediatedGraph_iff]
    refine ⟨isMediatedGraph_mono_domain hG'.1 (evenIntLattice_subset_intLattice 2), ?_⟩
    intro v _ w hw
    exact (isMediatedGraph_iff.mp hG'.1).1 (G.outNeighbors_subset_vertices v hw)
  have hbV : example2Point ∈ G.vertices := hG'.2 (mem_singleton_self _)
  have hbBase := example2_evenMediated_even_vertices_eq_base G hEven example2Point hbV
    example2Point_mem_evenIntLattice
  simp [example2Point, example2Base, pt2_eq_iff] at hbBase

end Papers.arxiv_2502_03288
