module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Petit, Geertrui Van de Voorde,
   "On certain blocking sets and the minimum weight of the code of generalised polygons",
   arXiv:2511.07697 (v1), https://arxiv.org/abs/2511.07697v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_07697.LeviEquivalences

/-!
# Blocking Sets in Weak Generalised Polygons

Formalization of Section 2.1 and Section 2.2 of `arXiv:2511.07697v1`, proved completely under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- Elementary parity properties of point and line distance spheres.
- General and specialized metric ball intersection identities.
- Finiteness (`finite_points_of_weak`, `finite_lines_of_weak`) and exact `Nat.card` point/line
  counting formulas (`natCard_points_of_weak_even`, `natCard_lines_of_weak_even`) for weak
  generalised `(2 * m)`-gons of order `(s, t)`.
- Reduction of small-set intersections to single lines.
- Lines as `𝒳`-blocking sets, double-counting lower bound for line-blocking sets, and the
  minimum-size lower bound `s + 1 ≤ C.ncard` for `𝒳`-blocking sets.

## Main declarations

- `Papers.arxiv_2511_07697.pointSphere_eq_empty_of_odd`,
  `Papers.arxiv_2511_07697.pointSphere_eq_gammaSphere_of_even`,
  `Papers.arxiv_2511_07697.pointSphere_inr_eq_empty_of_even`,
  `Papers.arxiv_2511_07697.pointSphere_eq_gammaSphere_inr_of_odd`.
- `Papers.arxiv_2511_07697.gammaBall_inter_gammaBall_eq`,
  `Papers.arxiv_2511_07697.gammaBall_inter_gammaBall_of_mem_gammaSphere_one`,
  `Papers.arxiv_2511_07697.pointBall_inter_pointBall_of_mem_gammaSphere_one`,
  `Papers.arxiv_2511_07697.pointBall_inter_pointBall_of_disjoint_lines`,
  `Papers.arxiv_2511_07697.pointBall_inter_pointBall_of_points_on_line`.
- `Papers.arxiv_2511_07697.finite_points_of_weak`,
  `Papers.arxiv_2511_07697.finite_lines_of_weak`,
  `Papers.arxiv_2511_07697.natCard_points_of_weak_even`,
  `Papers.arxiv_2511_07697.natCard_lines_of_weak_even`.
- `Papers.arxiv_2511_07697.exists_line_inter_pointBall_eq_inter_line`,
  `Papers.arxiv_2511_07697.exists_point_inter_pointBall_eq_inter_line`.
- `Papers.arxiv_2511_07697.ncard_inter_pointBall_eq_one_or`,
  `Papers.arxiv_2511_07697.line_isXBlockingSet`,
  `Papers.arxiv_2511_07697.geomSum_le_ncard_of_blocks_lines`,
  `Papers.arxiv_2511_07697.pow_sub_one_div_le_ncard_of_blocks_lines`,
  `Papers.arxiv_2511_07697.add_one_le_ncard_of_isXBlockingSet`.

## Source correspondence

- `main.tex` (`arXiv:2511.07697v1`):
  - Corollary `\label{gammaProperties}` (lines 321–331): `pointSphere_eq_empty_of_odd`,
    `pointSphere_eq_gammaSphere_of_even`, `pointSphere_inr_eq_empty_of_even`,
    `pointSphere_eq_gammaSphere_inr_of_odd`.
  - Lemma `\label{intersections1}` (lines 337–350): `gammaBall_inter_gammaBall_eq`.
  - Corollary `\label{intersections2}` (lines 353–379):
    `gammaBall_inter_gammaBall_of_mem_gammaSphere_one`,
    `pointBall_inter_pointBall_of_disjoint_lines`, `pointBall_inter_pointBall_of_points_on_line`.
  - Lemma `\label{starLemma}` (lines 401–441): `exists_line_inter_pointBall_eq_inter_line`,
    `exists_point_inter_pointBall_eq_inter_line`.
  - Lemma `\label{G4s}` and line blocking note (lines 448, 453–460):
    `ncard_inter_pointBall_eq_one_or`, `line_isXBlockingSet`.
  - Lemma `\label{smallC1}` (lines 464–474): `natCard_lines_of_weak_even`,
    `geomSum_le_ncard_of_blocks_lines`, `pow_sub_one_div_le_ncard_of_blocks_lines`.
  - Lemma `\label{smallC}` (lines 480–491): `add_one_le_ncard_of_isXBlockingSet`.

## Formalization Notes

- In the proof of Lemma `\label{starLemma}`(i) (`main.tex`, line 425), the inductive hypothesis
  yields `M ∈ ℒ_{≤ 2k - 2}(L)` rather than `M ∈ ℒ_{2k - 2}(L)`, so `N₁ ∈ ℒ_{≤ 2k}(L)` rather
  than `N₁ ∈ ℒ_{2k}(L)`; the theorem statement itself uses `ℒ_{≤ 2d - 2}(L)` and holds as
  stated.
- In Lemma `\label{smallC1}` (`main.tex`, lines 466 and 472) and Lemma `\label{smallC}` (line
  490), the rational expression `(s ^ m * t ^ m - 1) / (s * t - 1)` has zero denominator when
  `s = t = 1` (an ordinary `2 * m`-gon); the underlying geometric sum `∑ i < m, (s * t) ^ i`
  (equal to `m` at `s = t = 1` and matching the quotient whenever `1 < s * t`) holds uniformly
  for all `s, t ≥ 1` and `m ≥ 2`. Both the geometric-sum form and the Lean natural-division
  quotient form are provided.
-/

public section

namespace Papers.arxiv_2511_07697

open Configuration

/-! ### Section 1: Elementary Parity and Ball Inclusion Properties -/

section ParityAndBallHelpers

variable {P L : Type*} [Membership P L]

private lemma odd_toNat_of_odd {i : ℤ} (hi : Odd i) (hi0 : 0 ≤ i) : Odd i.toNat := by
  obtain ⟨k, rfl⟩ := hi
  exact ⟨k.toNat, by omega⟩

private lemma even_toNat_of_even {i : ℤ} (hi : Even i) (hi0 : 0 ≤ i) : Even i.toNat := by
  obtain ⟨k, rfl⟩ := hi
  exact ⟨k.toNat, by omega⟩

private lemma dist_eq_of_edist_eq_coe {u v : P ⊕ L} {k : ℕ}
    (h : (leviGraph P L).edist u v = (k : ℕ∞)) : (leviGraph P L).dist u v = k := by
  have hfin : (leviGraph P L).edist u v ≠ ⊤ := by rw [h]; exact ENat.natCast_ne_top k
  have hreach := SimpleGraph.reachable_of_edist_ne_top hfin
  rw [← hreach.coe_dist_eq_edist] at h
  exact Nat.cast_injective h

/-- Part (i) of `\label{gammaProperties}`: for a point `x : P` and odd `i : ℤ`, `𝒫ᵢ(x) = ∅`. -/
theorem pointSphere_eq_empty_of_odd (x : P) {i : ℤ} (hi : Odd i) :
    pointSphere P L i (Sum.inl x) = ∅ := by
  by_cases hi0 : 0 ≤ i
  · ext y
    simp only [mem_pointSphere_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro _ hed
    have hfin : (leviGraph P L).edist (Sum.inl x) (Sum.inl y) < ⊤ := by
      rw [hed]; exact ENat.natCast_lt_top _
    have hev := even_dist_leviGraph_inl_inl hfin
    rw [dist_eq_of_edist_eq_coe hed] at hev
    exact Nat.not_odd_iff_even.mpr hev (odd_toNat_of_odd hi hi0)
  · exact pointSphere_of_neg (not_le.mp hi0) (Sum.inl x)

/-- Part (i) of `\label{gammaProperties}`: for a point `x : P` and even `i : ℤ`,
`Sum.inl '' 𝒫ᵢ(x) = Γᵢ(x)`. -/
theorem pointSphere_eq_gammaSphere_of_even (x : P) {i : ℤ} (hi : Even i) :
    Sum.inl '' pointSphere P L i (Sum.inl x) = gammaSphere P L i (Sum.inl x) := by
  by_cases hi0 : 0 ≤ i
  · ext u
    rcases u with y | l
    · simp
    · simp only [Set.mem_image, reduceCtorEq, and_false, exists_false, mem_gammaSphere_iff,
        false_iff, not_and]
      intro _ hed
      have hfin : (leviGraph P L).edist (Sum.inl x) (Sum.inr l) < ⊤ := by
        rw [hed]; exact ENat.natCast_lt_top _
      have hodd := odd_dist_leviGraph_inl_inr hfin
      rw [dist_eq_of_edist_eq_coe hed] at hodd
      exact Nat.not_odd_iff_even.mpr (even_toNat_of_even hi hi0) hodd
  · rw [pointSphere_of_neg (not_le.mp hi0), gammaSphere_of_neg (not_le.mp hi0), Set.image_empty]

/-- Part (ii) of `\label{gammaProperties}`: for a line `l : L` and even `i : ℤ`, `𝒫ᵢ(l) = ∅`. -/
theorem pointSphere_inr_eq_empty_of_even (l : L) {i : ℤ} (hi : Even i) :
    pointSphere P L i (Sum.inr l) = ∅ := by
  by_cases hi0 : 0 ≤ i
  · ext y
    simp only [mem_pointSphere_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro _ hed
    have hfin : (leviGraph P L).edist (Sum.inr l) (Sum.inl y) < ⊤ := by
      rw [hed]; exact ENat.natCast_lt_top _
    have hodd := odd_dist_leviGraph_inr_inl hfin
    rw [dist_eq_of_edist_eq_coe hed] at hodd
    exact Nat.not_odd_iff_even.mpr (even_toNat_of_even hi hi0) hodd
  · exact pointSphere_of_neg (not_le.mp hi0) (Sum.inr l)

/-- Part (ii) of `\label{gammaProperties}`: for a line `l : L` and odd `i : ℤ`,
`Sum.inl '' 𝒫ᵢ(l) = Γᵢ(l)`. -/
theorem pointSphere_eq_gammaSphere_inr_of_odd (l : L) {i : ℤ} (hi : Odd i) :
    Sum.inl '' pointSphere P L i (Sum.inr l) = gammaSphere P L i (Sum.inr l) := by
  by_cases hi0 : 0 ≤ i
  · ext u
    rcases u with y | m
    · simp
    · simp only [Set.mem_image, reduceCtorEq, and_false, exists_false, mem_gammaSphere_iff,
        false_iff, not_and]
      intro _ hed
      have hfin : (leviGraph P L).edist (Sum.inr l) (Sum.inr m) < ⊤ := by
        rw [hed]; exact ENat.natCast_lt_top _
      have hev := even_dist_leviGraph_inr_inr hfin
      rw [dist_eq_of_edist_eq_coe hed] at hev
      exact Nat.not_odd_iff_even.mpr hev (odd_toNat_of_odd hi hi0)
  · rw [pointSphere_of_neg (not_le.mp hi0), gammaSphere_of_neg (not_le.mp hi0), Set.image_empty]

/-- Triangle-inequality inclusion for `gammaBall`: if `edist x y ≤ k`, then
`Γᵢ(y) ⊆ Γ_{≤ i + k}(x)`. -/
lemma gammaBall_subset_gammaBall_of_edist_le {x y : P ⊕ L} {i : ℤ} {k : ℕ}
    (hxy : (leviGraph P L).edist x y ≤ k) :
    gammaBall P L i y ⊆ gammaBall P L (i + k) x := by
  intro z hz
  rw [mem_gammaBall_iff] at hz ⊢
  refine ⟨by omega, ?_⟩
  have htoNat : (i + k).toNat = k + i.toNat := by omega
  rw [htoNat, Nat.cast_add]
  exact (leviGraph P L).edist_triangle.trans (add_le_add hxy hz.2)

/-- Triangle-inequality inclusion for `pointBall`: if `edist x y ≤ k`, then
`𝒫_{≤ i}(y) ⊆ 𝒫_{≤ i + k}(x)`. -/
lemma pointBall_subset_pointBall_of_edist_le {x y : P ⊕ L} {i : ℤ} {k : ℕ}
    (hxy : (leviGraph P L).edist x y ≤ k) :
    pointBall P L i y ⊆ pointBall P L (i + k) x := fun _ hp ↦
  inl_mem_gammaBall_iff.mp
    (gammaBall_subset_gammaBall_of_edist_le hxy (inl_mem_gammaBall_iff.mpr hp))

/-- Triangle-inequality inclusion for `lineBall`: if `edist x y ≤ k`, then
`ℒ_{≤ i}(y) ⊆ ℒ_{≤ i + k}(x)`. -/
lemma lineBall_subset_lineBall_of_edist_le {x y : P ⊕ L} {i : ℤ} {k : ℕ}
    (hxy : (leviGraph P L).edist x y ≤ k) :
    lineBall P L i y ⊆ lineBall P L (i + k) x := fun _ hl ↦
  inr_mem_gammaBall_iff.mp
    (gammaBall_subset_gammaBall_of_edist_le hxy (inr_mem_gammaBall_iff.mpr hl))

/-- Adjacent ball inclusion: if `(leviGraph P L).Adj x y`, then `Γ_{≤ i}(y) ⊆ Γ_{≤ i + 1}(x)`. -/
lemma gammaBall_subset_of_adj {x y : P ⊕ L} {i : ℤ} (h : (leviGraph P L).Adj x y) :
    gammaBall P L i y ⊆ gammaBall P L (i + 1) x :=
  gammaBall_subset_gammaBall_of_edist_le (k := 1) (SimpleGraph.edist_eq_one_iff_adj.mpr h).le

/-- Restricting a `gammaBall` equality to point vertices yields the corresponding `pointBall`
equality. -/
lemma pointBall_eq_inter_of_gammaBall {i j : ℤ} {x y₁ y₂ : P ⊕ L}
    (h : gammaBall P L i x = gammaBall P L j y₁ ∩ gammaBall P L j y₂) :
    pointBall P L i x = pointBall P L j y₁ ∩ pointBall P L j y₂ := by
  ext p
  simpa [inl_mem_gammaBall_iff] using congrArg (Sum.inl p ∈ ·) h

end ParityAndBallHelpers

/-! ### Section 2: Metric Ball Intersections -/

section BallIntersections

variable {P L : Type*} [Membership P L]

private lemma isPath_of_length_eq_dist {u v : P ⊕ L} (w : (leviGraph P L).Walk u v)
    (hw : w.length = (leviGraph P L).dist u v) : w.IsPath := by
  classical
  rw [← SimpleGraph.Walk.bypass_eq_self_iff_isPath, ← SimpleGraph.Walk.length_le_bypass_length_iff]
  rw [hw]
  exact SimpleGraph.dist_le w.bypass

private lemma not_mem_support_of_lt_dist_add {u v w : P ⊕ L} {d₁ d₂ : ℕ}
    (huv : (leviGraph P L).dist u v = d₁)
    (hlt : d₂ - d₁ < (leviGraph P L).dist v w)
    {p : (leviGraph P L).Walk u w} (hp : p.length ≤ d₂) :
    v ∉ p.support := by
  classical
  intro hv
  have hsp := congrArg SimpleGraph.Walk.length (p.take_spec hv)
  rw [SimpleGraph.Walk.length_append] at hsp
  have h1 : d₁ ≤ (p.takeUntil v hv).length := huv ▸ SimpleGraph.dist_le _
  have h2 : (leviGraph P L).dist v w ≤ (p.dropUntil v hv).length := SimpleGraph.dist_le _
  omega

/-- General metric ball intersection (`\label{intersections1}`, `main.tex` lines 337–350):
for `1 ≤ d₁ ≤ m - 1`, `1 ≤ d₂ ≤ 2 * m - d₁ - 1`, and elements `y₁, y₂` at distance `d₁` from `x`
and distance `2 * d₁` from each other, `Γ_{≤ d₂ - d₁}(x) = Γ_{≤ d₂}(y₁) ∩ Γ_{≤ d₂}(y₂)`. -/
theorem gammaBall_inter_gammaBall_eq {m d₁ d₂ : ℕ} [IsWeakGeneralizedPolygon P L (2 * m)]
    {x y₁ y₂ : P ⊕ L} (hd₁ : 1 ≤ d₁ ∧ d₁ ≤ m - 1) (hd₂ : 1 ≤ d₂ ∧ d₂ ≤ 2 * m - d₁ - 1)
    (hxy₁ : (leviGraph P L).edist x y₁ = d₁) (hxy₂ : (leviGraph P L).edist x y₂ = d₁)
    (hy₁₂ : (leviGraph P L).edist y₁ y₂ = (2 * d₁ : ℕ)) :
    gammaBall P L ((d₂ : ℤ) - d₁) x = gammaBall P L d₂ y₁ ∩ gammaBall P L d₂ y₂ := by
  classical
  refine Set.Subset.antisymm ?_ ?_
  · intro z hz
    rw [mem_gammaBall_iff] at hz
    have hle : d₁ ≤ d₂ := by omega
    have hto : ((d₂ : ℤ) - d₁).toNat = d₂ - d₁ := by omega
    rw [hto] at hz
    rw [Set.mem_inter_iff, mem_gammaBall_iff, mem_gammaBall_iff]
    refine ⟨⟨by omega, ?_⟩, ⟨by omega, ?_⟩⟩
    · calc (leviGraph P L).edist y₁ z
          ≤ (leviGraph P L).edist y₁ x + (leviGraph P L).edist x z :=
            (leviGraph P L).edist_triangle
        _ ≤ d₁ + (d₂ - d₁ : ℕ) :=
            add_le_add ((leviGraph P L).edist_comm.trans hxy₁).le hz.2
        _ = (d₂ : ℕ∞) := by norm_cast; omega
    · calc (leviGraph P L).edist y₂ z
          ≤ (leviGraph P L).edist y₂ x + (leviGraph P L).edist x z :=
            (leviGraph P L).edist_triangle
        _ ≤ d₁ + (d₂ - d₁ : ℕ) :=
            add_le_add ((leviGraph P L).edist_comm.trans hxy₂).le hz.2
        _ = (d₂ : ℕ∞) := by norm_cast; omega
  · intro z ⟨hz₁, hz₂⟩
    rw [mem_gammaBall_iff] at hz₁ hz₂
    have hto1 : ((d₂ : ℤ)).toNat = d₂ := Int.toNat_natCast d₂
    rw [hto1] at hz₁ hz₂
    by_cases hlt : d₂ < d₁
    · exfalso
      have htri : ((2 * d₁ : ℕ) : ℕ∞) ≤ (d₂ : ℕ∞) + (d₂ : ℕ∞) := by
        calc ((2 * d₁ : ℕ) : ℕ∞)
            = (leviGraph P L).edist y₁ y₂ := hy₁₂.symm
          _ ≤ (leviGraph P L).edist y₁ z + (leviGraph P L).edist z y₂ :=
              (leviGraph P L).edist_triangle
          _ ≤ (d₂ : ℕ∞) + (d₂ : ℕ∞) :=
              add_le_add hz₁.2 ((leviGraph P L).edist_comm.trans_le hz₂.2)
      rw [← Nat.cast_add, Nat.cast_le] at htri
      omega
    · by_contra hnot
      have hconn := IsWeakGeneralizedPolygon.connected_leviGraph (P := P) (L := L) (n := 2 * m)
      have hgirth := IsWeakGeneralizedPolygon.egirth_leviGraph (P := P) (L := L) (n := 2 * m)
      have hm2 : 2 ≤ m := IsWeakGeneralizedPolygon.two_le_of_even (P := P) (L := L) (m := m)
      have hle : d₁ ≤ d₂ := Nat.le_of_not_lt hlt
      have hto : ((d₂ : ℤ) - d₁).toNat = d₂ - d₁ := by omega
      have hxz_lt : d₂ - d₁ < (leviGraph P L).dist x z := by
        rw [mem_gammaBall_iff, hto, not_and] at hnot
        have hnot' := hnot (by omega)
        rw [← (hconn x z).coe_dist_eq_edist, Nat.cast_le] at hnot'
        omega
      have hdist_y₁x : (leviGraph P L).dist y₁ x = d₁ :=
        dist_eq_of_edist_eq_coe ((leviGraph P L).edist_comm.trans hxy₁)
      have hdist_y₂x : (leviGraph P L).dist y₂ x = d₁ :=
        dist_eq_of_edist_eq_coe ((leviGraph P L).edist_comm.trans hxy₂)
      have hdist_y₁y₂ : (leviGraph P L).dist y₁ y₂ = 2 * d₁ := dist_eq_of_edist_eq_coe hy₁₂
      obtain ⟨r₁, hr₁⟩ := hconn.exists_walk_length_eq_dist x y₁
      obtain ⟨r₂, hr₂⟩ := hconn.exists_walk_length_eq_dist x y₂
      let q := r₁.reverse.append r₂
      have hq_len : q.length = 2 * d₁ := by
        simp only [q, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse, hr₁, hr₂]
        have h1 : (leviGraph P L).dist x y₁ = d₁ := dist_eq_of_edist_eq_coe hxy₁
        have h2 : (leviGraph P L).dist x y₂ = d₁ := dist_eq_of_edist_eq_coe hxy₂
        omega
      have hq_path : q.IsPath := isPath_of_length_eq_dist q (hq_len.trans hdist_y₁y₂.symm)
      have hxq : x ∈ q.support :=
        (SimpleGraph.Walk.mem_support_append_iff _ _).mpr (Or.inr r₂.start_mem_support)
      obtain ⟨p₁, hp₁⟩ := hconn.exists_walk_length_eq_dist y₁ z
      obtain ⟨p₂, hp₂⟩ := hconn.exists_walk_length_eq_dist y₂ z
      have hp₁_le : p₁.length ≤ d₂ := by
        rw [hp₁, ← Nat.cast_le (α := ℕ∞), (hconn y₁ z).coe_dist_eq_edist]; exact hz₁.2
      have hp₂_le : p₂.length ≤ d₂ := by
        rw [hp₂, ← Nat.cast_le (α := ℕ∞), (hconn y₂ z).coe_dist_eq_edist]; exact hz₂.2
      have hx_not₁ : x ∉ p₁.support := not_mem_support_of_lt_dist_add hdist_y₁x hxz_lt hp₁_le
      have hx_not₂ : x ∉ p₂.support := not_mem_support_of_lt_dist_add hdist_y₂x hxz_lt hp₂_le
      let w := (p₁.append p₂.reverse).bypass
      have hw_path : w.IsPath := SimpleGraph.Walk.bypass_isPath _
      have hw_len : w.length ≤ 2 * d₂ := by
        have h1 := SimpleGraph.Walk.length_bypass_le_length (p₁.append p₂.reverse)
        rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse] at h1
        exact h1.trans (by omega)
      have hxw : x ∉ w.support := by
        intro hx
        have hx' := SimpleGraph.Walk.support_bypass_subset_support _ hx
        rw [SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.support_reverse,
          List.mem_reverse] at hx'
        exact hx'.elim hx_not₁ hx_not₂
      have hne : q ≠ w := fun hqw ↦ hxw (hqw ▸ hxq)
      obtain ⟨_, -, -, c, hc, hc_len⟩ := hq_path.exists_isCycle_length_le_add_of_ne hw_path hne
      have hg : 2 * (2 * m) ≤ c.length := Nat.cast_le.mp (hgirth ▸ hc.egirth_le_length)
      omega

/-- Part (i) of `\label{intersections2}` (`main.tex` lines 355–358): for distinct elements
`y₁ ≠ y₂` in `Γ₁(x)` and `1 ≤ d ≤ 2 * m - 2`, `Γ_{≤ d - 1}(x) = Γ_{≤ d}(y₁) ∩ Γ_{≤ d}(y₂)`. -/
theorem gammaBall_inter_gammaBall_of_mem_gammaSphere_one {m d : ℕ}
    [IsWeakGeneralizedPolygon P L (2 * m)] {x y₁ y₂ : P ⊕ L}
    (hy₁ : y₁ ∈ gammaSphere P L 1 x) (hy₂ : y₂ ∈ gammaSphere P L 1 x) (hne : y₁ ≠ y₂)
    (hd : 1 ≤ d ∧ d ≤ 2 * m - 2) :
    gammaBall P L ((d : ℤ) - 1) x = gammaBall P L d y₁ ∩ gammaBall P L d y₂ := by
  have hm2 : 2 ≤ m := IsWeakGeneralizedPolygon.two_le_of_even (P := P) (L := L) (m := m)
  rw [gammaSphere_one] at hy₁ hy₂
  have hed₁ : (leviGraph P L).edist x y₁ = (1 : ℕ) :=
    SimpleGraph.edist_eq_one_iff_adj.mpr hy₁
  have hed₂ : (leviGraph P L).edist x y₂ = (1 : ℕ) :=
    SimpleGraph.edist_eq_one_iff_adj.mpr hy₂
  have hed₁₂ : (leviGraph P L).edist y₁ y₂ = (2 * 1 : ℕ) := by
    rw [Nat.mul_one, Nat.cast_two]
    have hx_cn : x ∈ (leviGraph P L).commonNeighbors y₁ y₂ :=
      ⟨(SimpleGraph.mem_neighborSet (leviGraph P L) y₁ x).mpr hy₁.symm,
        (SimpleGraph.mem_neighborSet (leviGraph P L) y₂ x).mpr hy₂.symm⟩
    refine SimpleGraph.edist_eq_two_iff.mpr ⟨hne, ?_, ⟨x, hx_cn⟩⟩
    intro hadj
    have hc := leviGraphColoring P L
    have h1 := hc.valid hy₁
    have h2 := hc.valid hy₂
    have h3 := hc.valid hadj
    cases hx : hc x <;> cases hy1 : hc y₁ <;> cases hy2 : hc y₂ <;> simp_all
  exact gammaBall_inter_gammaBall_eq (m := m) (d₁ := 1) (d₂ := d)
    ⟨le_rfl, by omega⟩ ⟨hd.1, by omega⟩ hed₁ hed₂ hed₁₂

/-- Point-ball restriction of `\label{intersections2}`(i): for distinct elements `y₁ ≠ y₂` in
`Γ₁(x)` and `1 ≤ d ≤ 2 * m - 2`, `𝒫_{≤ d - 1}(x) = 𝒫_{≤ d}(y₁) ∩ 𝒫_{≤ d}(y₂)`. -/
theorem pointBall_inter_pointBall_of_mem_gammaSphere_one {m d : ℕ}
    [IsWeakGeneralizedPolygon P L (2 * m)] {x y₁ y₂ : P ⊕ L}
    (hy₁ : y₁ ∈ gammaSphere P L 1 x) (hy₂ : y₂ ∈ gammaSphere P L 1 x) (hne : y₁ ≠ y₂)
    (hd : 1 ≤ d ∧ d ≤ 2 * m - 2) :
    pointBall P L ((d : ℤ) - 1) x = pointBall P L d y₁ ∩ pointBall P L d y₂ :=
  pointBall_eq_inter_of_gammaBall
    (gammaBall_inter_gammaBall_of_mem_gammaSphere_one hy₁ hy₂ hne hd)

/-- Part (ii)(a) of `\label{intersections2}` (`main.tex` lines 359–364): if `1 ≤ r ≤ m - 1` and
`M₁, M₂` are disjoint lines intersecting `l`, then
`𝒫_{≤ 2r - 3}(l) = 𝒫_{≤ 2r - 1}(M₁) ∩ 𝒫_{≤ 2r - 1}(M₂)`. -/
theorem pointBall_inter_pointBall_of_disjoint_lines {m r : ℕ}
    [IsWeakGeneralizedPolygon P L (2 * m)] (hr : 1 ≤ r ∧ r ≤ m - 1) {l M₁ M₂ : L}
    (hdisj : Disjoint {p : P | p ∈ M₁} {p : P | p ∈ M₂})
    (hM₁ : ∃ p₁ : P, p₁ ∈ l ∧ p₁ ∈ M₁) (hM₂ : ∃ p₂ : P, p₂ ∈ l ∧ p₂ ∈ M₂) :
    pointBall P L (2 * (r : ℤ) - 3) (Sum.inr l) =
      pointBall P L (2 * (r : ℤ) - 1) (Sum.inr M₁) ∩
        pointBall P L (2 * (r : ℤ) - 1) (Sum.inr M₂) := by
  rcases eq_or_lt_of_le hr.1 with rfl | hr2
  · rw [show (2 * ((1 : ℕ) : ℤ) - 3 : ℤ) = -1 by omega,
      show (2 * ((1 : ℕ) : ℤ) - 1 : ℤ) = 1 by omega]
    rw [pointBall_of_neg (by omega)]
    ext p
    simp only [Set.mem_empty_iff_false, Set.mem_inter_iff, mem_pointBall_iff, zero_le_one,
      true_and, Int.toNat_one, Nat.cast_one, false_iff, not_and]
    intro hp₁ hp₂
    have hnot : ¬ ((leviGraph P L).edist (Sum.inr M₁) (Sum.inl p) = 0) := by simp
    have hed₁ : (leviGraph P L).edist (Sum.inr M₁) (Sum.inl p) = 1 :=
      le_antisymm hp₁ (Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr hnot))
    have hnot₂ : ¬ ((leviGraph P L).edist (Sum.inr M₂) (Sum.inl p) = 0) := by simp
    have hed₂ : (leviGraph P L).edist (Sum.inr M₂) (Sum.inl p) = 1 :=
      le_antisymm hp₂ (Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr hnot₂))
    have hmem₁ : p ∈ M₁ :=
      leviGraph_adj_inr_inl.mp (SimpleGraph.edist_eq_one_iff_adj.mp hed₁)
    have hmem₂ : p ∈ M₂ :=
      leviGraph_adj_inr_inl.mp (SimpleGraph.edist_eq_one_iff_adj.mp hed₂)
    exact Set.disjoint_left.mp hdisj hmem₁ hmem₂
  · have hm3 : 3 ≤ m := by omega
    obtain ⟨p₁, hp₁l, hp₁M⟩ := hM₁
    obtain ⟨p₂, hp₂l, hp₂M⟩ := hM₂
    have hneM₁ : l ≠ M₁ := fun heq ↦
      Set.disjoint_left.mp hdisj (heq ▸ hp₂l) hp₂M
    have hneM₂ : l ≠ M₂ := fun heq ↦
      Set.disjoint_left.mp hdisj hp₁M (heq ▸ hp₁l)
    have hneM : M₁ ≠ M₂ := fun heq ↦
      Set.disjoint_left.mp hdisj hp₁M (heq ▸ hp₁M)
    have hl₁ : (leviGraph P L).edist (Sum.inr l) (Sum.inr M₁) = (2 : ℕ) := by
      rw [Nat.cast_two]
      exact SimpleGraph.edist_eq_two_iff.mpr
        ⟨fun h ↦ hneM₁ (Sum.inr.inj h), not_leviGraph_adj_inr_inr,
          ⟨Sum.inl p₁, leviGraph_adj_inr_inl.mpr hp₁l, leviGraph_adj_inl_inr.mpr hp₁M⟩⟩
    have hl₂ : (leviGraph P L).edist (Sum.inr l) (Sum.inr M₂) = (2 : ℕ) := by
      rw [Nat.cast_two]
      exact SimpleGraph.edist_eq_two_iff.mpr
        ⟨fun h ↦ hneM₂ (Sum.inr.inj h), not_leviGraph_adj_inr_inr,
          ⟨Sum.inl p₂, leviGraph_adj_inr_inl.mpr hp₂l, leviGraph_adj_inl_inr.mpr hp₂M⟩⟩
    have hM₁₂ : (leviGraph P L).edist (Sum.inr M₁) (Sum.inr M₂) = (2 * 2 : ℕ) := by
      have hconn := IsWeakGeneralizedPolygon.connected_leviGraph (P := P) (L := L) (n := 2 * m)
      let w : (leviGraph P L).Walk (Sum.inr M₁) (Sum.inr M₂) :=
        SimpleGraph.Walk.cons (leviGraph_adj_inr_inl.mpr hp₁M)
          (SimpleGraph.Walk.cons (leviGraph_adj_inl_inr.mpr hp₁l)
            (SimpleGraph.Walk.cons (leviGraph_adj_inr_inl.mpr hp₂l)
              (SimpleGraph.Walk.cons (leviGraph_adj_inl_inr.mpr hp₂M) .nil)))
      have hle4 : (leviGraph P L).dist (Sum.inr M₁) (Sum.inr M₂) ≤ 4 := by
        simpa [w] using SimpleGraph.dist_le w
      have hed_top : (leviGraph P L).edist (Sum.inr M₁) (Sum.inr M₂) < ⊤ := by
        rw [← (hconn _ _).coe_dist_eq_edist]
        exact ENat.natCast_lt_top _
      have hev := even_dist_leviGraph_inr_inr (P := P) (L := L) (l₁ := M₁) (l₂ := M₂) hed_top
      have hne0 : (leviGraph P L).dist (Sum.inr M₁) (Sum.inr M₂) ≠ 0 := by
        intro h0
        exact hneM (Sum.inr.inj ((hconn _ _).dist_eq_zero_iff.mp h0))
      have hne2 : (leviGraph P L).dist (Sum.inr M₁) (Sum.inr M₂) ≠ 2 := by
        intro h2
        have hed2 : (leviGraph P L).edist (Sum.inr M₁) (Sum.inr M₂) = 2 := by
          rw [← (hconn _ _).coe_dist_eq_edist, h2, Nat.cast_two]
        obtain ⟨u, hu₁, hu₂⟩ := (SimpleGraph.edist_eq_two_iff.mp hed2).2.2
        rw [SimpleGraph.mem_neighborSet] at hu₁ hu₂
        rcases u with p | m'
        · exact Set.disjoint_left.mp hdisj
            (leviGraph_adj_inr_inl.mp hu₁) (leviGraph_adj_inl_inr.mp hu₂)
        · exact not_leviGraph_adj_inr_inr (P := P) (L := L) (l₁ := M₁) (l₂ := m') hu₁
      obtain ⟨k, hk⟩ := hev
      have hdist4 : (leviGraph P L).dist (Sum.inr M₁) (Sum.inr M₂) = 2 * 2 := by omega
      rw [← (hconn _ _).coe_dist_eq_edist, hdist4]
    have hgb := gammaBall_inter_gammaBall_eq (P := P) (L := L) (m := m)
      (d₁ := 2) (d₂ := 2 * r - 1) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hl₁ hl₂ hM₁₂
    have hpb := pointBall_eq_inter_of_gammaBall hgb
    have h1 : ((2 * r - 1 : ℕ) : ℤ) - ((2 : ℕ) : ℤ) = 2 * (r : ℤ) - 3 := by omega
    have h2 : ((2 * r - 1 : ℕ) : ℤ) = 2 * (r : ℤ) - 1 := by omega
    rw [h1, h2] at hpb
    exact hpb

/-- Part (ii)(b) of `\label{intersections2}` (`main.tex` lines 365–368): if `1 ≤ r ≤ m - 1` and
`v₁ ≠ v₂` lie on `l`, then `𝒫_{≤ 2r - 1}(l) = 𝒫_{≤ 2r}(v₁) ∩ 𝒫_{≤ 2r}(v₂)`. -/
theorem pointBall_inter_pointBall_of_points_on_line {m r : ℕ}
    [IsWeakGeneralizedPolygon P L (2 * m)] (hr : 1 ≤ r ∧ r ≤ m - 1) {l : L} {v₁ v₂ : P}
    (hv₁ : v₁ ∈ l) (hv₂ : v₂ ∈ l) (hne : v₁ ≠ v₂) :
    pointBall P L (2 * (r : ℤ) - 1) (Sum.inr l) =
      pointBall P L (2 * (r : ℤ)) (Sum.inl v₁) ∩
        pointBall P L (2 * (r : ℤ)) (Sum.inl v₂) := by
  have hm2 : 2 ≤ m := IsWeakGeneralizedPolygon.two_le_of_even (P := P) (L := L) (m := m)
  have hy₁ : Sum.inl v₁ ∈ gammaSphere P L 1 (Sum.inr l) := by
    rw [gammaSphere_one, Set.mem_ofPred_eq]
    exact leviGraph_adj_inr_inl.mpr hv₁
  have hy₂ : Sum.inl v₂ ∈ gammaSphere P L 1 (Sum.inr l) := by
    rw [gammaSphere_one, Set.mem_ofPred_eq]
    exact leviGraph_adj_inr_inl.mpr hv₂
  have hpb := pointBall_inter_pointBall_of_mem_gammaSphere_one (P := P) (L := L) (m := m)
    (d := 2 * r) hy₁ hy₂ (fun h ↦ hne (Sum.inl.inj h)) ⟨by omega, by omega⟩
  simpa [Nat.cast_mul] using hpb

end BallIntersections

/-! ### Section 3: Finiteness and Weak Polygon Sphere Counting -/

section WeakFinitenessAndCounting

private lemma finite_edist_le_of_locallyFinite {V : Type*} {G : SimpleGraph V}
    (hfin : ∀ u : V, (G.neighborSet u).Finite) (u₀ : V) :
    ∀ k : ℕ, {v : V | G.edist u₀ v ≤ k}.Finite
  | 0 => by
    have heq : {v : V | G.edist u₀ v ≤ (0 : ℕ)} = {u₀} := by
      ext v
      rw [Set.mem_ofPred_eq, Set.mem_singleton_iff, Nat.cast_zero, nonpos_iff_eq_zero,
        SimpleGraph.edist_eq_zero_iff, eq_comm]
    exact heq ▸ Set.finite_singleton u₀
  | k + 1 => by
    have ih := finite_edist_le_of_locallyFinite hfin u₀ k
    refine (ih.union (ih.biUnion fun x _ ↦ hfin x)).subset fun v hv ↦ ?_
    obtain ⟨w, hw⟩ := SimpleGraph.exists_walk_of_edist_ne_top
      (lt_of_le_of_lt hv (ENat.natCast_lt_top (k + 1))).ne
    have hlen : w.length ≤ k + 1 := Nat.cast_le.mp (hw.trans_le hv)
    by_cases hlek : w.length ≤ k
    · exact Or.inl (hw.symm.trans_le (Nat.cast_le.mpr hlek))
    · have hwk : w.length = k + 1 := by omega
      rcases hrev : w.reverse with _ | @⟨_, x, _, hadj, q⟩
      · have hc := congrArg SimpleGraph.Walk.length hrev; simp [hwk] at hc
      · have hqlen : q.reverse.length = k := by
          have hc := congrArg SimpleGraph.Walk.length hrev
          simp [hwk] at hc; rw [SimpleGraph.Walk.length_reverse]; omega
        exact Or.inr (Set.mem_biUnion
          (q.reverse.edist_le.trans (Nat.cast_le.mpr hqlen.le)) hadj.symm)

/-- In a weak generalised `n`-gon of polygon order `(s, t)`, the point set `P` is finite. -/
theorem finite_points_of_weak {P L : Type*} [Membership P L] {n s t : ℕ}
    [hW : IsWeakGeneralizedPolygon P L n] [HasPolygonOrder P L s t] : Finite P := by
  obtain ⟨u₀⟩ := hW.nonempty_elements
  have hball := finite_edist_le_of_locallyFinite (G := leviGraph P L)
    (HasPolygonOrder.finite_adj_leviGraph (s := s) (t := t)) u₀ n
  have hfin : Finite (P ⊕ L) := Set.finite_univ_iff.mp
    (hball.subset fun _ _ ↦ SimpleGraph.edist_le_ediam.trans hW.ediam_leviGraph.le)
  exact @Finite.of_injective P (P ⊕ L) hfin Sum.inl Sum.inl_injective

/-- In a weak generalised `n`-gon of polygon order `(s, t)`, the line set `L` is finite. -/
theorem finite_lines_of_weak {P L : Type*} [Membership P L] {n s t : ℕ}
    [IsWeakGeneralizedPolygon P L n] [HasPolygonOrder P L s t] : Finite L := by
  let _ := IsWeakGeneralizedPolygon.dual (P := P) (L := L) (n := n)
  exact finite_points_of_weak (P := Dual L) (L := Dual P) (n := n) (s := t) (t := s)

variable {P L : Type*} [Membership P L]

private lemma exists_shortest_isPath_cons_of_weak {p₀ : P} {r : ℕ} (hr₁ : 1 ≤ r) {v u : P ⊕ L}
    (hv : v ∈ leviSphere P L p₀ r) (hadj : (leviGraph P L).Adj v u)
    (hu : u ∈ leviSphere P L p₀ (r - 1)) :
    ∃ q : (leviGraph P L).Walk v (Sum.inl p₀), q.IsPath ∧ q.length = r ∧ q.snd = u := by
  classical
  have hreach : (leviGraph P L).Reachable u (Sum.inl p₀) :=
    (SimpleGraph.reachable_of_edist_ne_top
      (by rw [mem_leviSphere_iff.mp hu]; exact ENat.natCast_ne_top _)).symm
  have hdist : (leviGraph P L).dist u (Sum.inl p₀) = r - 1 := by
    rw [SimpleGraph.dist_comm, SimpleGraph.dist, mem_leviSphere_iff.mp hu]; rfl
  obtain ⟨p, hp_path, hp_len⟩ := hreach.exists_path_of_dist
  have hv_not : v ∉ p.support := fun hv_mem ↦ by
    have hlen_le : (p.dropUntil v hv_mem).length ≤ r - 1 := by
      have hspec := congrArg SimpleGraph.Walk.length (p.take_spec hv_mem)
      rw [SimpleGraph.Walk.length_append, hp_len, hdist] at hspec; omega
    have hed : ((r : ℕ) : ℕ∞) ≤ ((r - 1 : ℕ) : ℕ∞) :=
      (mem_leviSphere_iff.mp hv).symm.trans_le <|
        (p.dropUntil v hv_mem).reverse.edist_le.trans <| by
          rw [SimpleGraph.Walk.length_reverse]; exact Nat.cast_le.mpr hlen_le
    have := Nat.cast_le.mp hed; omega
  refine ⟨SimpleGraph.Walk.cons hadj p,
    (SimpleGraph.Walk.cons_isPath_iff hadj p).mpr ⟨hp_path, hv_not⟩, ?_, by simp⟩
  rw [SimpleGraph.Walk.length_cons, hp_len, hdist]; omega

private lemma existsUnique_adj_mem_leviSphere_sub_one_of_weak {n : ℕ}
    [hW : IsWeakGeneralizedPolygon P L n] {p₀ : P} {r : ℕ} {v : P ⊕ L}
    (hv : v ∈ leviSphere P L p₀ r) (hr₁ : 1 ≤ r) (hr₂ : r ≤ n - 1) :
    ∃! u : P ⊕ L, (leviGraph P L).Adj v u ∧ u ∈ leviSphere P L p₀ (r - 1) := by
  obtain ⟨w, hw⟩ := SimpleGraph.exists_walk_of_edist_eq_coe hv
  have hex : ∃ u : P ⊕ L, (leviGraph P L).Adj v u ∧ u ∈ leviSphere P L p₀ (r - 1) := by
    rcases hrev : w.reverse with _ | @⟨_, u, _, hadj, q⟩
    · have hc := congrArg SimpleGraph.Walk.length hrev; simp [hw] at hc; omega
    · have hqlen : q.reverse.length = r - 1 := by
        have hc := congrArg SimpleGraph.Walk.length hrev
        simp [hw] at hc; rw [SimpleGraph.Walk.length_reverse]; omega
      have hu_le : (leviGraph P L).edist (Sum.inl p₀) u ≤ (r - 1 : ℕ) :=
        q.reverse.edist_le.trans (Nat.cast_le.mpr hqlen.le)
      rcases mem_leviSphere_sub_one_or_add_one_of_adj hr₁ hv hadj with hu | hu
      · exact ⟨u, hadj, hu⟩
      · have hbad := Nat.cast_le.mp ((mem_leviSphere_iff.mp hu).symm.trans_le hu_le); omega
  obtain ⟨u, hadj, hu⟩ := hex
  refine ⟨u, ⟨hadj, hu⟩, fun u' ⟨hadj', hu'⟩ ↦ ?_⟩
  by_contra hne
  obtain ⟨q₁, hq₁_path, hq₁_len, hq₁_snd⟩ := exists_shortest_isPath_cons_of_weak hr₁ hv hadj' hu'
  obtain ⟨q₂, hq₂_path, hq₂_len, hq₂_snd⟩ := exists_shortest_isPath_cons_of_weak hr₁ hv hadj hu
  have hq_ne : q₁ ≠ q₂ := fun hq ↦
    hne (hq₁_snd.symm.trans ((congrArg SimpleGraph.Walk.snd hq).trans hq₂_snd))
  obtain ⟨_, -, -, c, hc, hc_len⟩ := hq₁_path.exists_isCycle_length_le_add_of_ne hq₂_path hq_ne
  have hg' : 2 * n ≤ c.length := Nat.cast_le.mp (hW.egirth_leviGraph ▸ hc.egirth_le_length)
  have h3 := hW.three_le_gonality; omega

private lemma ncard_rel_eq_mul {α β : Type*} [Finite α] [Finite β]
    (A : Set α) (B : Set β) (R : α → β → Prop) {c : ℕ}
    (h : ∀ a ∈ A, {b : β | b ∈ B ∧ R a b}.ncard = c) :
    {q : α × β | q.1 ∈ A ∧ q.2 ∈ B ∧ R q.1 q.2}.ncard = A.ncard * c := by
  classical
  cases nonempty_fintype α; cases nonempty_fintype β
  let e : ↑{q : α × β | q.1 ∈ A ∧ q.2 ∈ B ∧ R q.1 q.2} ≃
      Σ a : A, {b : β // b ∈ B ∧ R a.1 b} :=
    ⟨fun q ↦ ⟨⟨q.1.1, q.2.1⟩, ⟨q.1.2, q.2.2⟩⟩, fun ab ↦ ⟨(ab.1.1, ab.2.1), ab.1.2, ab.2.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, Nat.card_congr e, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_sigma]
  have hfib : ∀ a : A, Fintype.card {b : β // b ∈ B ∧ R a.1 b} = c := fun a ↦ by
    rw [← Nat.card_eq_fintype_card]; exact (Nat.card_coe_set_eq _).trans (h a.1 a.2)
  simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul]

private lemma ncard_rel_eq_mul_right {α β : Type*} [Finite α] [Finite β]
    (A : Set α) (B : Set β) (R : α → β → Prop) {c : ℕ}
    (h : ∀ b ∈ B, {a : α | a ∈ A ∧ R a b}.ncard = c) :
    {q : α × β | q.1 ∈ A ∧ q.2 ∈ B ∧ R q.1 q.2}.ncard = B.ncard * c := by
  let e : ↑{q : α × β | q.1 ∈ A ∧ q.2 ∈ B ∧ R q.1 q.2} ≃
      ↑{q : β × α | q.1 ∈ B ∧ q.2 ∈ A ∧ R q.2 q.1} :=
    ⟨fun q ↦ ⟨q.1.swap, q.2.2.1, q.2.1, q.2.2.2⟩,
     fun q ↦ ⟨q.1.swap, q.2.2.1, q.2.1, q.2.2.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [← ncard_rel_eq_mul B A (fun b a ↦ R a b) h, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr e

section WeakEvenCounts

variable {m s t : ℕ}

private lemma ncard_leviSphere_succ_eq_mul_weak [IsWeakGeneralizedPolygon P L (2 * m)]
    [HasPolygonOrder P L s t] (p₀ : P) {r c : ℕ} (hr : r + 1 ≤ 2 * m - 1)
    (hfwd : ∀ u ∈ leviSphere P L p₀ r,
      {v : P ⊕ L | v ∈ leviSphere P L p₀ (r + 1) ∧ (leviGraph P L).Adj u v}.ncard = c) :
    (leviSphere P L p₀ (r + 1)).ncard = (leviSphere P L p₀ r).ncard * c := by
  have : Finite P := finite_points_of_weak (P := P) (L := L) (n := 2 * m) (s := s) (t := t)
  have : Finite L := finite_lines_of_weak (P := P) (L := L) (n := 2 * m) (s := s) (t := t)
  have hL := ncard_rel_eq_mul (leviSphere P L p₀ r) (leviSphere P L p₀ (r + 1))
    (leviGraph P L).Adj hfwd
  have hR := ncard_rel_eq_mul_right (leviSphere P L p₀ r) (leviSphere P L p₀ (r + 1))
    (leviGraph P L).Adj (c := 1) fun v hv ↦ by
      obtain ⟨u₀, ⟨hadj₀, hu₀⟩, huniq⟩ :=
        existsUnique_adj_mem_leviSphere_sub_one_of_weak (n := 2 * m) hv (by omega) hr
      rw [Nat.add_sub_cancel] at hu₀ huniq
      refine Set.ncard_eq_one.mpr ⟨u₀, Set.ext fun u ↦ ⟨fun ⟨hu, hadj⟩ ↦ huniq u ⟨hadj.symm, hu⟩,
        ?_⟩⟩
      rintro rfl; exact ⟨hu₀, hadj₀.symm⟩
  simpa using hR.symm.trans hL

private lemma ncard_linesThrough_mem_leviSphere_add_one_weak
    [IsWeakGeneralizedPolygon P L (2 * m)] [HasPolygonOrder P L s t] {p₀ x : P} {j : ℕ}
    (hj₁ : 1 ≤ j) (hj₂ : j < m) (hx : Sum.inl x ∈ leviSphere P L p₀ (2 * j)) :
    {l : L | x ∈ l ∧ Sum.inr l ∈ leviSphere P L p₀ (2 * j + 1)}.ncard = t := by
  have hfin : {l : L | x ∈ l}.Finite := HasPolygonOrder.finite_linesThrough_set (s := s) (t := t) x
  have hAB_eq : {l : L | x ∈ l ∧ Sum.inr l ∈ leviSphere P L p₀ (2 * j - 1)} ∪
      {l : L | x ∈ l ∧ Sum.inr l ∈ leviSphere P L p₀ (2 * j + 1)} = {l : L | x ∈ l} := by
    ext l; refine ⟨fun h ↦ h.elim (·.1) (·.1), fun hxl ↦ ?_⟩
    rcases mem_leviSphere_sub_one_or_add_one_of_adj (by omega) hx
        (leviGraph_adj_inl_inr.mpr hxl) with h | h
    · exact Or.inl ⟨hxl, h⟩
    · exact Or.inr ⟨hxl, h⟩
  have hdisj : Disjoint {l : L | x ∈ l ∧ Sum.inr l ∈ leviSphere P L p₀ (2 * j - 1)}
      {l : L | x ∈ l ∧ Sum.inr l ∈ leviSphere P L p₀ (2 * j + 1)} :=
    Set.disjoint_left.mpr fun _ hlA hlB ↦ by
      have := Nat.cast_injective ((mem_leviSphere_iff.mp hlA.2).symm.trans
        (mem_leviSphere_iff.mp hlB.2)); omega
  have hback : {l : L | x ∈ l ∧ Sum.inr l ∈ leviSphere P L p₀ (2 * j - 1)}.ncard = 1 := by
    obtain ⟨u, ⟨hadj, hu⟩, huniq⟩ :=
      existsUnique_adj_mem_leviSphere_sub_one_of_weak (n := 2 * m) hx (by omega) (by omega)
    rcases u with _ | l₀
    · exact False.elim hadj
    · refine Set.ncard_eq_one.mpr ⟨l₀, Set.ext fun l ↦ ⟨fun hl ↦ ?_, ?_⟩⟩
      · exact Sum.inr.inj (huniq (Sum.inr l) ⟨hl.1, hl.2⟩)
      · rintro rfl; exact ⟨hadj, hu⟩
  have hunion := Set.ncard_union_eq hdisj (hfin.subset fun _ h ↦ h.1) (hfin.subset fun _ h ↦ h.1)
  rw [hAB_eq, HasPolygonOrder.ncard_linesThrough (s := s) (t := t) x, hback] at hunion
  omega

private lemma ncard_pointsOn_mem_leviSphere_add_two_weak
    [IsWeakGeneralizedPolygon P L (2 * m)] [HasPolygonOrder P L s t] {p₀ : P} {l : L} {j : ℕ}
    (hj : j < m) (hl : Sum.inr l ∈ leviSphere P L p₀ (2 * j + 1)) :
    {x : P | x ∈ l ∧ Sum.inl x ∈ leviSphere P L p₀ (2 * j + 2)}.ncard = s := by
  have hfin : {x : P | x ∈ l}.Finite := HasPolygonOrder.finite_pointsOn_set (s := s) (t := t) l
  have hAB_eq : {x : P | x ∈ l ∧ Sum.inl x ∈ leviSphere P L p₀ (2 * j)} ∪
      {x : P | x ∈ l ∧ Sum.inl x ∈ leviSphere P L p₀ (2 * j + 2)} = {x : P | x ∈ l} := by
    ext x; refine ⟨fun h ↦ h.elim (·.1) (·.1), fun hxl ↦ ?_⟩
    rcases mem_leviSphere_sub_one_or_add_one_of_adj (by omega) hl
        (leviGraph_adj_inr_inl.mpr hxl) with h | h
    · exact Or.inl ⟨hxl, h⟩
    · exact Or.inr ⟨hxl, h⟩
  have hdisj : Disjoint {x : P | x ∈ l ∧ Sum.inl x ∈ leviSphere P L p₀ (2 * j)}
      {x : P | x ∈ l ∧ Sum.inl x ∈ leviSphere P L p₀ (2 * j + 2)} :=
    Set.disjoint_left.mpr fun _ hxA hxB ↦ by
      have := Nat.cast_injective ((mem_leviSphere_iff.mp hxA.2).symm.trans
        (mem_leviSphere_iff.mp hxB.2)); omega
  have hback : {x : P | x ∈ l ∧ Sum.inl x ∈ leviSphere P L p₀ (2 * j)}.ncard = 1 := by
    obtain ⟨u, ⟨hadj, hu⟩, huniq⟩ :=
      existsUnique_adj_mem_leviSphere_sub_one_of_weak (n := 2 * m) hl (by omega) (by omega)
    rcases u with x₀ | _
    · refine Set.ncard_eq_one.mpr ⟨x₀, Set.ext fun x ↦ ⟨fun hx ↦ ?_, ?_⟩⟩
      · exact Sum.inl.inj (huniq (Sum.inl x) ⟨hx.1, hx.2⟩)
      · rintro rfl; exact ⟨hadj, hu⟩
    · exact False.elim hadj
  have hunion := Set.ncard_union_eq hdisj (hfin.subset fun _ h ↦ h.1) (hfin.subset fun _ h ↦ h.1)
  rw [hAB_eq, HasPolygonOrder.ncard_pointsOn (s := s) (t := t) l, hback] at hunion
  omega

private lemma ncard_leviSphere_step_even_of_odd_weak [IsWeakGeneralizedPolygon P L (2 * m)]
    [HasPolygonOrder P L s t] (p₀ : P) {j : ℕ} (hj : j + 1 < m) :
    (leviSphere P L p₀ (2 * j + 2)).ncard = (leviSphere P L p₀ (2 * j + 1)).ncard * s :=
  ncard_leviSphere_succ_eq_mul_weak (m := m) (s := s) (t := t) p₀ (r := 2 * j + 1) (c := s)
    (by omega) fun u hu ↦ by
      rcases u with x | l
      · exact False.elim
          (Nat.not_odd_iff_even.mpr (even_of_inl_mem_leviSphere (L := L) hu) ⟨j, rfl⟩)
      · have himg : {v : P ⊕ L | v ∈ leviSphere P L p₀ (2 * j + 2) ∧
            (leviGraph P L).Adj (Sum.inr l) v} =
            Sum.inl '' {x : P | x ∈ l ∧ Sum.inl x ∈ leviSphere P L p₀ (2 * j + 2)} := by
          ext v; rcases v with x | _ <;> simp [and_comm]
        rw [himg, Set.ncard_image_of_injective _ Sum.inl_injective]
        exact ncard_pointsOn_mem_leviSphere_add_two_weak (m := m) (s := s) (t := t)
          (by omega) hu

private lemma ncard_leviSphere_step_odd_of_even_weak [IsWeakGeneralizedPolygon P L (2 * m)]
    [HasPolygonOrder P L s t] (p₀ : P) {j : ℕ} (hj₁ : 1 ≤ j) (hj₂ : j < m) :
    (leviSphere P L p₀ (2 * j + 1)).ncard = (leviSphere P L p₀ (2 * j)).ncard * t :=
  ncard_leviSphere_succ_eq_mul_weak (m := m) (s := s) (t := t) p₀ (r := 2 * j) (c := t)
    (by omega) fun u hu ↦ by
      rcases u with x | l
      · have himg : {v : P ⊕ L | v ∈ leviSphere P L p₀ (2 * j + 1) ∧
            (leviGraph P L).Adj (Sum.inl x) v} =
            Sum.inr '' {l : L | x ∈ l ∧ Sum.inr l ∈ leviSphere P L p₀ (2 * j + 1)} := by
          ext v; rcases v with _ | l <;> simp [and_comm]
        rw [himg, Set.ncard_image_of_injective _ Sum.inr_injective]
        exact ncard_linesThrough_mem_leviSphere_add_one_weak (m := m) (s := s) (t := t) hj₁ hj₂ hu
      · exact False.elim
          (Nat.not_odd_iff_even.mpr ⟨j, two_mul j⟩ (odd_of_inr_mem_leviSphere (P := P) hu))

private lemma ncard_leviSphere_odd_weak [IsWeakGeneralizedPolygon P L (2 * m)]
    [HasPolygonOrder P L s t] (p₀ : P) {j : ℕ} (hj : j < m) :
    (leviSphere P L p₀ (2 * j + 1)).ncard = (t + 1) * (s * t) ^ j := by
  have hm : 2 ≤ m := IsWeakGeneralizedPolygon.two_le_of_even (P := P) (L := L)
  induction j with
  | zero =>
    have h := ncard_leviSphere_succ_eq_mul_weak (m := m) (s := s) (t := t) p₀ (r := 0) (c := t + 1)
      (by omega) fun u hu ↦ by
        rw [leviSphere_zero, Set.mem_singleton_iff] at hu; subst hu
        have heq : {v : P ⊕ L | v ∈ leviSphere P L p₀ 1 ∧ (leviGraph P L).Adj (Sum.inl p₀) v} =
            {v : P ⊕ L | (leviGraph P L).Adj (Sum.inl p₀) v} := by
          ext v; simp [SimpleGraph.edist_eq_one_iff_adj]
        rw [heq]
        exact HasPolygonOrder.ncard_adj_leviGraph_inl (P := P) (L := L) (s := s) (t := t) p₀
    simpa using h
  | succ j ih =>
    have hstep1 := ncard_leviSphere_step_odd_of_even_weak (L := L) (m := m) (s := s) (t := t) p₀
      (j := j + 1) (by omega) hj
    have hstep2 := ncard_leviSphere_step_even_of_odd_weak (L := L) (m := m) (s := s) (t := t) p₀ hj
    have h2 : 2 * (j + 1) = 2 * j + 2 := by ring
    rw [hstep1, h2, hstep2, ih (by omega)]; ring

private lemma ncard_leviSphere_even_weak [IsWeakGeneralizedPolygon P L (2 * m)]
    [HasPolygonOrder P L s t] (p₀ : P) {j : ℕ} (hj₁ : 1 ≤ j) (hj₂ : j < m) :
    (leviSphere P L p₀ (2 * j)).ncard = s * (t + 1) * (s * t) ^ (j - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  have h2 : 2 * (k + 1) = 2 * k + 2 := by ring
  rw [h2, ncard_leviSphere_step_even_of_odd_weak (L := L) (m := m) (s := s) (t := t) p₀ hj₂,
    ncard_leviSphere_odd_weak (L := L) (m := m) (s := s) (t := t) p₀ (by omega),
    Nat.add_sub_cancel]; ring

private lemma ncard_leviSphere_two_mul_weak [hW : IsWeakGeneralizedPolygon P L (2 * m)]
    [HasPolygonOrder P L s t] (p₀ : P) :
    (leviSphere P L p₀ (2 * m)).ncard = s ^ m * t ^ (m - 1) := by
  have : Finite P := finite_points_of_weak (P := P) (L := L) (n := 2 * m) (s := s) (t := t)
  have : Finite L := finite_lines_of_weak (P := P) (L := L) (n := 2 * m) (s := s) (t := t)
  have hm : 2 ≤ m := IsWeakGeneralizedPolygon.two_le_of_even (P := P) (L := L)
  obtain ⟨k, hmk⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hk_lt : k < m := by omega
  have h2m1 : 2 * m - 1 = 2 * k + 1 := by omega
  have h2m2 : 2 * m = 2 * k + 2 := by omega
  have hL := ncard_rel_eq_mul (leviSphere P L p₀ (2 * m - 1)) (leviSphere P L p₀ (2 * m))
    (leviGraph P L).Adj (c := s) fun u hu ↦ by
      rw [h2m1] at hu
      rcases u with x | l
      · exact False.elim
          (Nat.not_odd_iff_even.mpr (even_of_inl_mem_leviSphere (L := L) hu) ⟨k, rfl⟩)
      · have himg : {v : P ⊕ L | v ∈ leviSphere P L p₀ (2 * m) ∧
            (leviGraph P L).Adj (Sum.inr l) v} =
            Sum.inl '' {x : P | x ∈ l ∧ Sum.inl x ∈ leviSphere P L p₀ (2 * k + 2)} := by
          rw [h2m2]; ext v; rcases v with x | _ <;> simp [and_comm]
        rw [himg, Set.ncard_image_of_injective _ Sum.inl_injective]
        exact ncard_pointsOn_mem_leviSphere_add_two_weak (m := m) (s := s) (t := t) hk_lt hu
  have hR := ncard_rel_eq_mul_right (leviSphere P L p₀ (2 * m - 1)) (leviSphere P L p₀ (2 * m))
    (leviGraph P L).Adj (c := t + 1) fun v hv ↦ by
      rcases v with x | l
      · have heq : {u : P ⊕ L | u ∈ leviSphere P L p₀ (2 * m - 1) ∧
            (leviGraph P L).Adj u (Sum.inl x)} =
            {u : P ⊕ L | (leviGraph P L).Adj (Sum.inl x) u} := by
          ext u; rcases u with _ | l
          · simp
          · simp only [Set.mem_ofPred_eq, leviGraph_adj_inr_inl, leviGraph_adj_inl_inr,
              and_iff_right_iff_imp]
            intro hxl
            rcases mem_leviSphere_sub_one_or_add_one_of_adj (by omega) hv
                (leviGraph_adj_inl_inr.mpr hxl) with h | h
            · exact h
            · exfalso
              have hle : ((2 * m + 1 : ℕ) : ℕ∞) ≤ (2 * m : ℕ) :=
                (mem_leviSphere_iff.mp h).symm.trans_le
                  (SimpleGraph.edist_le_ediam.trans hW.ediam_leviGraph.le)
              have := Nat.cast_le.mp hle; omega
        rw [heq]; exact HasPolygonOrder.ncard_adj_leviGraph_inl (s := s) (t := t) x
      · exact False.elim
          (Nat.not_odd_iff_even.mpr ⟨m, two_mul m⟩ (odd_of_inr_mem_leviSphere (P := P) hv))
  have heq := hR.symm.trans hL
  rw [h2m1, ncard_leviSphere_odd_weak (m := m) (s := s) (t := t) p₀ hk_lt] at heq
  refine Nat.eq_of_mul_eq_mul_right (Nat.succ_pos t) ?_
  change (leviSphere P L p₀ (2 * m)).ncard * (t + 1) = s ^ m * t ^ (m - 1) * (t + 1)
  rw [heq, hmk, Nat.add_sub_cancel]; ring

private lemma geom_sphere_sum_identity (s t : ℕ) : ∀ k : ℕ,
    1 + (∑ i ∈ Finset.range k, s * (t + 1) * (s * t) ^ i) + s ^ (k + 1) * t ^ k =
      (s + 1) * ∑ i ∈ Finset.range (k + 1), (s * t) ^ i
  | 0 => by simp; ring
  | k + 1 => by
    calc 1 + (∑ i ∈ Finset.range (k + 1), s * (t + 1) * (s * t) ^ i) + s ^ (k + 2) * t ^ (k + 1)
        = (1 + (∑ i ∈ Finset.range k, s * (t + 1) * (s * t) ^ i) + s ^ (k + 1) * t ^ k) +
            (s + 1) * (s * t) ^ (k + 1) := by
          rw [Finset.sum_range_succ, mul_pow s t k, mul_pow s t (k + 1)]; ring
      _ = (s + 1) * (∑ i ∈ Finset.range (k + 1), (s * t) ^ i) + (s + 1) * (s * t) ^ (k + 1) := by
          rw [geom_sphere_sum_identity s t k]
      _ = (s + 1) * ∑ i ∈ Finset.range (k + 2), (s * t) ^ i := by
          conv_rhs => rw [show k + 2 = (k + 1) + 1 from rfl, Finset.sum_range_succ, mul_add]

/-- Exact `Nat.card` point formula for a weak generalised `(2 * m)`-gon of order `(s, t)`:
`Nat.card P = (s + 1) * ∑ i ∈ Finset.range m, (s * t) ^ i`. -/
theorem natCard_points_of_weak_even [hW : IsWeakGeneralizedPolygon P L (2 * m)]
    [HasPolygonOrder P L s t] :
    Nat.card P = (s + 1) * ∑ i ∈ Finset.range m, (s * t) ^ i := by
  classical
  have : Finite P := finite_points_of_weak (P := P) (L := L) (n := 2 * m) (s := s) (t := t)
  cases nonempty_fintype P
  obtain ⟨p₀⟩ := IsWeakGeneralizedPolygon.nonempty_points (P := P) (L := L) (n := 2 * m)
  have hm : 2 ≤ m := IsWeakGeneralizedPolygon.two_le_of_even (P := P) (L := L)
  let layer : ℕ → Finset P := fun j ↦
    Finset.univ.filter fun x : P ↦ Sum.inl x ∈ leviSphere P L p₀ (2 * j)
  have huniv : (Finset.univ : Finset P) = (Finset.range (m + 1)).biUnion layer := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter,
      true_and, true_iff, layer]
    have hconn := hW.connected_leviGraph
    obtain ⟨w, hw⟩ := hconn.exists_walk_length_eq_edist (Sum.inl p₀) (Sum.inl x)
    obtain ⟨j, hj_eq⟩ := even_length_walk_inl_inl w
    have hle : w.length ≤ 2 * m := Nat.cast_le.mp <|
      hw.trans_le (SimpleGraph.edist_le_ediam.trans hW.ediam_leviGraph.le)
    refine ⟨j, by omega, ?_⟩
    rw [mem_leviSphere_iff, ← hw, hj_eq, two_mul]
  have hdisj : (Finset.range (m + 1) : Set ℕ).PairwiseDisjoint layer := fun i _ j _ hij ↦ by
    rw [Function.onFun, Finset.disjoint_left]
    intro x hxi hxj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_leviSphere_iff, layer] at hxi hxj
    have := Nat.cast_injective (hxi.symm.trans hxj); omega
  have hlayer_card : ∀ j, (layer j).card = (leviSphere P L p₀ (2 * j)).ncard := fun j ↦ by
    have himg : leviSphere P L p₀ (2 * j) =
        Sum.inl '' {x : P | Sum.inl x ∈ leviSphere P L p₀ (2 * j)} := by
      ext v; rcases v with x | l
      · simp
      · simp only [Set.mem_image, reduceCtorEq, and_false, exists_false, iff_false]
        exact fun hl ↦ Nat.not_odd_iff_even.mpr ⟨j, two_mul j⟩ (odd_of_inr_mem_leviSphere hl)
    rw [himg, Set.ncard_image_of_injective _ Sum.inl_injective, ← Nat.card_coe_set_eq,
      Nat.card_eq_fintype_card, Fintype.card_ofFinset]
    rfl
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ, huniv, Finset.card_biUnion hdisj]
  simp_rw [hlayer_card]
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  simp only [Nat.mul_zero, ncard_leviSphere_zero,
    ncard_leviSphere_two_mul_weak (m := k + 1) (s := s) (t := t) p₀, Nat.add_sub_cancel]
  have hmid : ∑ i ∈ Finset.range k, (leviSphere P L p₀ (2 * (i + 1))).ncard =
      ∑ i ∈ Finset.range k, s * (t + 1) * (s * t) ^ i := Finset.sum_congr rfl fun i hi ↦ by
    rw [ncard_leviSphere_even_weak (m := k + 1) (s := s) (t := t) p₀ (by omega)
      (Nat.add_lt_add_right (Finset.mem_range.mp hi) 1), Nat.add_sub_cancel]
  rw [hmid, add_comm _ 1, geom_sphere_sum_identity s t k]

/-- Exact `Nat.card` line formula for a weak generalised `(2 * m)`-gon of order `(s, t)`:
`Nat.card L = (t + 1) * ∑ i ∈ Finset.range m, (s * t) ^ i`. -/
theorem natCard_lines_of_weak_even [IsWeakGeneralizedPolygon P L (2 * m)]
    [HasPolygonOrder P L s t] :
    Nat.card L = (t + 1) * ∑ i ∈ Finset.range m, (s * t) ^ i := by
  let _ := IsWeakGeneralizedPolygon.dual (P := P) (L := L) (n := 2 * m)
  rw [Nat.card_congr Dual.toDual]
  simpa only [mul_comm t s] using
    natCard_points_of_weak_even (P := Dual L) (L := Dual P) (m := m) (s := t) (t := s)

end WeakEvenCounts

end WeakFinitenessAndCounting

/-! ### Section 4: The Star Lemma -/

section StarLemma

variable {P L : Type*} [Membership P L] {m s t : ℕ}

private lemma disjoint_lines_of_mem_of_ne [hW : IsWeakGeneralizedPolygon P L (2 * m)]
    {M N₁ N₂ : L} {v₁ v₂ : P} (hv₁M : v₁ ∈ M) (hv₂M : v₂ ∈ M) (hne_v : v₁ ≠ v₂)
    (hv₁N : v₁ ∈ N₁) (hv₂N : v₂ ∈ N₂) (hN₁ : N₁ ≠ M) (hN₂ : N₂ ≠ M) :
    Disjoint {p : P | p ∈ N₁} {p : P | p ∈ N₂} := by
  rw [Set.disjoint_left]
  intro p hp₁ hp₂
  have hp₁' : p ∈ N₁ := hp₁
  have hp₂' : p ∈ N₂ := hp₂
  have hPL := IsWeakGeneralizedPolygon.partialLinear (P := P) (L := L) (n := 2 * m)
  by_cases hpv₁ : p = v₁
  · subst hpv₁
    exact hN₂ (hPL.eq_of_ne_point hne_v hv₁M hv₂M hp₂' hv₂N).symm
  · by_cases hpv₂ : p = v₂
    · subst hpv₂
      exact hN₁ (hPL.eq_of_ne_point hne_v hv₁M hv₂M hv₁N hp₁').symm
    · let w₁ : (leviGraph P L).Walk (Sum.inr M) (Sum.inl p) :=
        SimpleGraph.Walk.cons (leviGraph_adj_inr_inl.mpr hv₁M)
          (SimpleGraph.Walk.cons (leviGraph_adj_inl_inr.mpr hv₁N)
            (SimpleGraph.Walk.cons (leviGraph_adj_inr_inl.mpr hp₁') .nil))
      let w₂ : (leviGraph P L).Walk (Sum.inr M) (Sum.inl p) :=
        SimpleGraph.Walk.cons (leviGraph_adj_inr_inl.mpr hv₂M)
          (SimpleGraph.Walk.cons (leviGraph_adj_inl_inr.mpr hv₂N)
            (SimpleGraph.Walk.cons (leviGraph_adj_inr_inl.mpr hp₂') .nil))
      have hw₁ : w₁.IsPath := by
        simp [w₁, SimpleGraph.Walk.isPath_def, Ne.symm hpv₁, Ne.symm hN₁]
      have hw₂ : w₂.IsPath := by
        simp [w₂, SimpleGraph.Walk.isPath_def, Ne.symm hpv₂, Ne.symm hN₂]
      have hne_w : w₁ ≠ w₂ := fun h ↦
        hne_v (Sum.inl.inj (congrArg (fun w ↦ w.getVert 1) h))
      obtain ⟨_, -, -, c, hc, hc_len⟩ := hw₁.exists_isCycle_length_le_add_of_ne hw₂ hne_w
      have hg : 2 * (2 * m) ≤ c.length :=
        Nat.cast_le.mp (hW.egirth_leviGraph ▸ hc.egirth_le_length)
      have hm2 : 2 ≤ m := IsWeakGeneralizedPolygon.two_le_of_even (P := P) (L := L)
      simp only [w₁, w₂, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hc_len
      omega

private lemma exists_disjoint_inter_empty_of_ncard_lt [Finite P] {C : Set P} {M : L}
    [HasPolygonOrder P L s t] (hC : C.ncard < s + 1) {A : P → Set P}
    (hdisj : ∀ ⦃v₁ v₂ : P⦄, v₁ ∈ M → v₂ ∈ M → v₁ ≠ v₂ → Disjoint (A v₁) (A v₂)) :
    ∃ v : P, v ∈ M ∧ C ∩ A v = ∅ := by
  classical
  by_contra hnone
  push Not at hnone
  have hex : ∀ v : {v : P // v ∈ M}, ∃ p : P, p ∈ C ∧ p ∈ A v.1 := fun v ↦
    Set.nonempty_def.mp (hnone v.1 v.2)
  let f : {v : P // v ∈ M} → ↥C := fun v ↦
    ⟨Classical.choose (hex v), (Classical.choose_spec (hex v)).1⟩
  have hf_inj : Function.Injective f := by
    intro v₁ v₂ hfeq
    by_contra hne
    have h1 := (Classical.choose_spec (hex v₁)).2
    have h2 := (Classical.choose_spec (hex v₂)).2
    have heq : Classical.choose (hex v₁) = Classical.choose (hex v₂) :=
      congrArg Subtype.val hfeq
    exact Set.disjoint_left.mp (hdisj v₁.2 v₂.2 (fun h ↦ hne (Subtype.ext h))) h1 (heq ▸ h2)
  have hle : Nat.card {v : P // v ∈ M} ≤ Nat.card ↥C :=
    Nat.card_le_card_of_injective f hf_inj
  have hcardM : Nat.card {v : P // v ∈ M} = s + 1 := by
    change Nat.card ↥{v : P | v ∈ M} = s + 1
    rw [Nat.card_coe_set_eq {v : P | v ∈ M}, HasPolygonOrder.ncard_pointsOn (s := s) (t := t) M]
  rw [hcardM, Nat.card_coe_set_eq] at hle
  omega

/-- Part (i) of `\label{starLemma}` (`main.tex` lines 401–426): for `C : Set P` with
`C.ncard < s + 1`, `1 ≤ d ≤ m - 1`, and any line `l : L`, there is a line
`M ∈ ℒ_{≤ 2d - 2}(l)` satisfying `C ∩ 𝒫_{≤ 2d - 1}(M) = C ∩ 𝒫₁(l)`. -/
theorem exists_line_inter_pointBall_eq_inter_line [hW : IsWeakGeneralizedPolygon P L (2 * m)]
    [HasPolygonOrder P L s t] {C : Set P} (hC : C.ncard < s + 1) {d : ℕ}
    (hd1 : 1 ≤ d) (hdm : d ≤ m - 1) (l : L) :
    ∃ M ∈ lineBall P L (2 * (d : ℤ) - 2) (Sum.inr l),
      C ∩ pointBall P L (2 * (d : ℤ) - 1) (Sum.inr M) = C ∩ pointSphere P L 1 (Sum.inr l) := by
  classical
  have : Finite P := finite_points_of_weak (P := P) (L := L) (n := 2 * m) (s := s) (t := t)
  induction d, hd1 using Nat.le_induction with
  | base =>
    refine ⟨l, ?_, ?_⟩
    · simp only [mem_lineBall_iff]
      refine ⟨by omega, ?_⟩
      simp
    · have hpb : pointBall P L (2 * ((1 : ℕ) : ℤ) - 1) (Sum.inr l) =
          pointSphere P L 1 (Sum.inr l) := by
        ext p
        simp only [mem_pointBall_iff, mem_pointSphere_iff]
        have h1 : (2 * ((1 : ℕ) : ℤ) - 1 : ℤ) = 1 := by omega
        rw [h1]
        refine ⟨fun ⟨h0, hle⟩ ↦ ⟨h0, ?_⟩, fun ⟨h0, heq⟩ ↦ ⟨h0, heq.le⟩⟩
        have hpos : 0 < (leviGraph P L).edist (Sum.inr l) (Sum.inl p) :=
          SimpleGraph.edist_pos_of_ne (by simp)
        exact le_antisymm hle (Order.one_le_iff_pos.mpr hpos)
      rw [hpb]
  | succ k hk ih =>
    obtain ⟨M, hM_ball, hM_eq⟩ := ih (by omega)
    have hN_ex : ∀ v : P, ∃ N : L, v ∈ N ∧ N ≠ M := fun v ↦ by
      obtain ⟨l₁, l₂, hl₁, hl₂, hne⟩ := hW.two_le_linesThrough v
      by_cases h1 : l₁ = M
      · exact ⟨l₂, hl₂, fun h2 ↦ hne (h1.trans h2.symm)⟩
      · exact ⟨l₁, hl₁, h1⟩
    let N : P → L := fun v ↦ Classical.choose (hN_ex v)
    have hN_mem : ∀ v : P, v ∈ N v := fun v ↦ (Classical.choose_spec (hN_ex v)).1
    have hN_ne : ∀ v : P, N v ≠ M := fun v ↦ (Classical.choose_spec (hN_ex v)).2
    let A : P → Set P := fun v ↦
      pointBall P L (2 * ((k + 1 : ℕ) : ℤ) - 1) (Sum.inr (N v)) \
        pointBall P L (2 * ((k + 1 : ℕ) : ℤ) - 3) (Sum.inr M)
    have hA_disj : ∀ ⦃v₁ v₂ : P⦄, v₁ ∈ M → v₂ ∈ M → v₁ ≠ v₂ → Disjoint (A v₁) (A v₂) := by
      intro v₁ v₂ hv₁M hv₂M hne
      have hdisjN : Disjoint {p : P | p ∈ N v₁} {p : P | p ∈ N v₂} :=
        disjoint_lines_of_mem_of_ne (m := m) hv₁M hv₂M hne (hN_mem v₁) (hN_mem v₂)
          (hN_ne v₁) (hN_ne v₂)
      have hinter := pointBall_inter_pointBall_of_disjoint_lines (P := P) (L := L) (m := m)
        (r := k + 1) ⟨by omega, hdm⟩ hdisjN ⟨v₁, hv₁M, hN_mem v₁⟩ ⟨v₂, hv₂M, hN_mem v₂⟩
      rw [Set.disjoint_left]
      intro p hp₁ hp₂
      have hp_both : p ∈ pointBall P L (2 * ((k + 1 : ℕ) : ℤ) - 1) (Sum.inr (N v₁)) ∩
          pointBall P L (2 * ((k + 1 : ℕ) : ℤ) - 1) (Sum.inr (N v₂)) := ⟨hp₁.1, hp₂.1⟩
      rw [← hinter] at hp_both
      exact hp₁.2 hp_both
    obtain ⟨v, hvM, hv_empty⟩ := exists_disjoint_inter_empty_of_ncard_lt (P := P) (L := L)
      (s := s) (t := t) hC hA_disj
    have hed_MN : (leviGraph P L).edist (Sum.inr (N v)) (Sum.inr M) ≤ (2 : ℕ) := by
      have h1 : (leviGraph P L).edist (Sum.inr (N v)) (Sum.inl v) = 1 :=
        SimpleGraph.edist_eq_one_iff_adj.mpr (leviGraph_adj_inr_inl.mpr (hN_mem v))
      have h2 : (leviGraph P L).edist (Sum.inl v) (Sum.inr M) = 1 :=
        SimpleGraph.edist_eq_one_iff_adj.mpr (leviGraph_adj_inl_inr.mpr hvM)
      calc (leviGraph P L).edist (Sum.inr (N v)) (Sum.inr M)
          ≤ (leviGraph P L).edist (Sum.inr (N v)) (Sum.inl v) +
            (leviGraph P L).edist (Sum.inl v) (Sum.inr M) := (leviGraph P L).edist_triangle
        _ = 2 := by rw [h1, h2]; norm_cast
    have hball_sub : pointBall P L (2 * (k : ℤ) - 1) (Sum.inr M) ⊆
        pointBall P L (2 * ((k + 1 : ℕ) : ℤ) - 1) (Sum.inr (N v)) := by
      have hsub := pointBall_subset_pointBall_of_edist_le (i := 2 * (k : ℤ) - 1) hed_MN
      have heq : (2 * (k : ℤ) - 1 : ℤ) + (2 : ℕ) = 2 * ((k + 1 : ℕ) : ℤ) - 1 := by omega
      rwa [heq] at hsub
    refine ⟨N v, ?_, ?_⟩
    · rw [mem_lineBall_iff] at hM_ball ⊢
      refine ⟨by omega, ?_⟩
      have hto1 : (2 * (k : ℤ) - 2).toNat = 2 * k - 2 := by omega
      have hto2 : (2 * ((k + 1 : ℕ) : ℤ) - 2).toNat = 2 * k := by omega
      rw [hto1] at hM_ball
      rw [hto2]
      calc (leviGraph P L).edist (Sum.inr l) (Sum.inr (N v))
          ≤ (leviGraph P L).edist (Sum.inr l) (Sum.inr M) +
            (leviGraph P L).edist (Sum.inr M) (Sum.inr (N v)) := (leviGraph P L).edist_triangle
        _ ≤ (2 * k - 2 : ℕ) + (2 : ℕ) :=
            add_le_add hM_ball.2 ((leviGraph P L).edist_comm.trans_le hed_MN)
        _ = ((2 * k : ℕ) : ℕ∞) := by norm_cast; omega
    · have h31 : (2 * ((k + 1 : ℕ) : ℤ) - 3 : ℤ) = 2 * (k : ℤ) - 1 := by omega
      rw [← hM_eq]
      refine Set.Subset.antisymm ?_ (Set.inter_subset_inter_right C hball_sub)
      intro p ⟨hpC, hpB⟩
      refine ⟨hpC, ?_⟩
      by_contra hnotM
      have hpA : p ∈ A v := ⟨hpB, by rwa [h31]⟩
      exact Set.eq_empty_iff_forall_notMem.mp hv_empty p ⟨hpC, hpA⟩

/-- Part (ii) of `\label{starLemma}` (`main.tex` lines 405, 427–440): for `C : Set P` with
`C.ncard < s + 1`, `1 ≤ d ≤ m - 1`, and any line `l : L`, there is a point
`v ∈ 𝒫_{≤ 2d - 1}(l)` satisfying `C ∩ 𝒫_{≤ 2d}(v) = C ∩ 𝒫₁(l)`. -/
theorem exists_point_inter_pointBall_eq_inter_line [IsWeakGeneralizedPolygon P L (2 * m)]
    [HasPolygonOrder P L s t] {C : Set P} (hC : C.ncard < s + 1) {d : ℕ}
    (hd1 : 1 ≤ d) (hdm : d ≤ m - 1) (l : L) :
    ∃ v ∈ pointBall P L (2 * (d : ℤ) - 1) (Sum.inr l),
      C ∩ pointBall P L (2 * (d : ℤ)) (Sum.inl v) = C ∩ pointSphere P L 1 (Sum.inr l) := by
  have : Finite P := finite_points_of_weak (P := P) (L := L) (n := 2 * m) (s := s) (t := t)
  obtain ⟨M, hM_ball, hM_eq⟩ :=
    exists_line_inter_pointBall_eq_inter_line (m := m) (s := s) (t := t) hC hd1 hdm l
  let A : P → Set P := fun v ↦
    pointBall P L (2 * (d : ℤ)) (Sum.inl v) \ pointBall P L (2 * (d : ℤ) - 1) (Sum.inr M)
  have hA_disj : ∀ ⦃v₁ v₂ : P⦄, v₁ ∈ M → v₂ ∈ M → v₁ ≠ v₂ → Disjoint (A v₁) (A v₂) := by
    intro v₁ v₂ hv₁ hv₂ hne
    have hinter := pointBall_inter_pointBall_of_points_on_line (P := P) (L := L) (m := m)
      ⟨hd1, hdm⟩ hv₁ hv₂ hne
    rw [Set.disjoint_left]
    intro p hp₁ hp₂
    have hp_both : p ∈ pointBall P L (2 * (d : ℤ)) (Sum.inl v₁) ∩
        pointBall P L (2 * (d : ℤ)) (Sum.inl v₂) := ⟨hp₁.1, hp₂.1⟩
    rw [← hinter] at hp_both
    exact hp₁.2 hp_both
  obtain ⟨v, hvM, hv_empty⟩ := exists_disjoint_inter_empty_of_ncard_lt (P := P) (L := L)
    (s := s) (t := t) hC hA_disj
  have hed_vM : (leviGraph P L).edist (Sum.inl v) (Sum.inr M) ≤ (1 : ℕ) :=
    (SimpleGraph.edist_eq_one_iff_adj.mpr (leviGraph_adj_inl_inr.mpr hvM)).le
  have hball_sub : pointBall P L (2 * (d : ℤ) - 1) (Sum.inr M) ⊆
      pointBall P L (2 * (d : ℤ)) (Sum.inl v) := by
    have hsub := pointBall_subset_pointBall_of_edist_le (i := 2 * (d : ℤ) - 1) hed_vM
    have heq : (2 * (d : ℤ) - 1 : ℤ) + (1 : ℕ) = 2 * (d : ℤ) := by omega
    rwa [heq] at hsub
  refine ⟨v, ?_, ?_⟩
  · have hed_lM := (mem_lineBall_iff.mp hM_ball).2
    have hto : (2 * (d : ℤ) - 2).toNat = 2 * d - 2 := by omega
    rw [hto] at hed_lM
    rw [mem_pointBall_iff]
    refine ⟨by omega, ?_⟩
    have hto' : (2 * (d : ℤ) - 1).toNat = 2 * d - 1 := by omega
    rw [hto']
    calc (leviGraph P L).edist (Sum.inr l) (Sum.inl v)
        ≤ (leviGraph P L).edist (Sum.inr l) (Sum.inr M) +
          (leviGraph P L).edist (Sum.inr M) (Sum.inl v) := (leviGraph P L).edist_triangle
      _ ≤ (2 * d - 2 : ℕ) + (1 : ℕ) :=
          add_le_add hed_lM ((leviGraph P L).edist_comm.trans_le hed_vM)
      _ = ((2 * d - 1 : ℕ) : ℕ∞) := by norm_cast; omega
  · rw [← hM_eq]
    refine Set.Subset.antisymm ?_ (Set.inter_subset_inter_right C hball_sub)
    intro p ⟨hpC, hpB⟩
    refine ⟨hpC, ?_⟩
    by_contra hnotM
    exact Set.eq_empty_iff_forall_notMem.mp hv_empty p ⟨hpC, hpB, hnotM⟩

end StarLemma

/-! ### Section 5: Lines as `𝒳`-Blocking Sets and Lower Bounds (`\label{G4s}`–`\label{smallC}`) -/

section BlockingSetBounds

variable {P L : Type*} [Membership P L] {m s t : ℕ}

/-- Lemma `\label{G4s}` (`main.tex` lines 453–460): every line `l : L` intersects
`𝒫_{≤ 2m - 2}(v)` in either `1` or `s + 1` points. -/
theorem ncard_inter_pointBall_eq_one_or [IsWeakGeneralizedPolygon P L (2 * m)]
    [HasPolygonOrder P L s t] (v : P) (l : L) :
    ({p : P | p ∈ l} ∩ pointBall P L (2 * (m : ℤ) - 2) (Sum.inl v)).ncard = 1 ∨
      ({p : P | p ∈ l} ∩ pointBall P L (2 * (m : ℤ) - 2) (Sum.inl v)).ncard = s + 1 := by
  have hm2 : 2 ≤ m := IsWeakGeneralizedPolygon.two_le_of_even (P := P) (L := L)
  obtain ⟨d, hd1, hdm, hed⟩ := exists_edist_point_line_odd (m := m) v l
  obtain ⟨w, ⟨hwl, hwd, hw_other⟩, _⟩ := existsUnique_point_edist_even_of_line hd1 hdm hed
  have hto : (2 * (m : ℤ) - 2).toNat = 2 * m - 2 := by omega
  rcases lt_or_eq_of_le hdm with hlt | hdm_eq
  · right
    have heq : {p : P | p ∈ l} ∩ pointBall P L (2 * (m : ℤ) - 2) (Sum.inl v) =
        {p : P | p ∈ l} := by
      refine Set.inter_eq_left.mpr fun p hpl ↦ ?_
      rw [mem_pointBall_iff, hto]
      refine ⟨by omega, ?_⟩
      by_cases hpw : p = w
      · rw [hpw, hwd]; exact Nat.cast_le.mpr (by omega)
      · rw [hw_other p hpl hpw]; exact Nat.cast_le.mpr (by omega)
    rw [heq, HasPolygonOrder.ncard_pointsOn (s := s) (t := t) l]
  · left
    have hwd' : (leviGraph P L).edist (Sum.inl v) (Sum.inl w) = (2 * m - 2 : ℕ) := by
      simpa [hdm_eq] using hwd
    have hw_other' : ∀ w' : P, w' ∈ l → w' ≠ w →
        (leviGraph P L).edist (Sum.inl v) (Sum.inl w') = (2 * m : ℕ) := by
      simpa [hdm_eq] using hw_other
    have heq : {p : P | p ∈ l} ∩ pointBall P L (2 * (m : ℤ) - 2) (Sum.inl v) = {w} := by
      ext p
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, mem_pointBall_iff,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨hpl, -, hed_le⟩
        by_contra hne
        rw [hto, hw_other' p hpl hne] at hed_le
        have := Nat.cast_le.mp hed_le
        omega
      · rintro rfl
        exact ⟨hwl, by omega, by rw [hto, hwd']⟩
    rw [heq, Set.ncard_singleton]

/-- Every line of a weak generalised `(2 * m)`-gon is an `𝒳`-blocking set (`main.tex` line 448). -/
theorem line_isXBlockingSet [IsWeakGeneralizedPolygon P L (2 * m)] (l : L) :
    IsXBlockingSet P L m {p : P | p ∈ l} := by
  have hm2 : 2 ≤ m := IsWeakGeneralizedPolygon.two_le_of_even (P := P) (L := L)
  rw [isXBlockingSet_iff]
  intro v
  obtain ⟨d, hd1, hdm, hed⟩ := exists_edist_point_line_odd (m := m) v l
  obtain ⟨w, ⟨hwl, hwd, -⟩, -⟩ := existsUnique_point_edist_even_of_line hd1 hdm hed
  have hto : (2 * (m : ℤ) - 2).toNat = 2 * m - 2 := by omega
  refine ⟨w, hwl, ?_⟩
  rw [mem_pointBall_iff, hto]
  exact ⟨by omega, by rw [hwd]; exact Nat.cast_le.mpr (by omega)⟩

private lemma geomSum_mul_sub_one {a : ℕ} (ha : 1 ≤ a) :
    ∀ k : ℕ, (∑ i ∈ Finset.range k, a ^ i) * (a - 1) = a ^ k - 1
  | 0 => by simp
  | k + 1 => by
    have hpow : 1 ≤ a ^ k := Nat.one_le_pow k a ha
    have hpow2 : a ^ k ≤ a ^ (k + 1) := by
      rw [pow_succ]; exact Nat.le_mul_of_pos_right _ ha
    rw [Finset.sum_range_succ, add_mul, geomSum_mul_sub_one ha k]
    have hterm : a ^ k * (a - 1) = a ^ (k + 1) - a ^ k := by
      rw [Nat.mul_sub_left_distrib, mul_one, pow_succ]
    rw [hterm]
    omega

private lemma pow_sub_one_div_le_geomSum {a : ℕ} (ha : 1 ≤ a) (k : ℕ) :
    (a ^ k - 1) / (a - 1) ≤ ∑ i ∈ Finset.range k, a ^ i := by
  by_cases ha1 : a = 1
  · subst ha1; simp
  · have hpos : 0 < a - 1 := by omega
    rw [← geomSum_mul_sub_one ha k, Nat.mul_div_cancel _ hpos]

/-- Lemma `\label{smallC1}` (`main.tex` lines 464–474), geometric-sum form: any point set `B`
meeting every line in at least one point satisfies `∑ i ∈ Finset.range m, (s * t) ^ i ≤ B.ncard`. -/
theorem geomSum_le_ncard_of_blocks_lines [IsWeakGeneralizedPolygon P L (2 * m)]
    [HasPolygonOrder P L s t] {B : Set P}
    (hB : ∀ l : L, 1 ≤ (pointSphere P L 1 (Sum.inr l) ∩ B).ncard) :
    ∑ i ∈ Finset.range m, (s * t) ^ i ≤ B.ncard := by
  classical
  have : Finite P := finite_points_of_weak (P := P) (L := L) (n := 2 * m) (s := s) (t := t)
  have : Finite L := finite_lines_of_weak (P := P) (L := L) (n := 2 * m) (s := s) (t := t)
  let X : Set (P × L) := {q : P × L | q.1 ∈ B ∧ q.2 ∈ Set.univ ∧ q.1 ∈ q.2}
  have hX : X.ncard = B.ncard * (t + 1) :=
    ncard_rel_eq_mul B (Set.univ : Set L) (fun p l ↦ p ∈ l) fun p _ ↦ by
      simpa using HasPolygonOrder.ncard_linesThrough (s := s) (t := t) p
  have hex : ∀ l : L, ∃ p : P, p ∈ B ∧ p ∈ l := fun l ↦ by
    have hpos := hB l
    have hne : (pointSphere P L 1 (Sum.inr l) ∩ B).Nonempty :=
      Set.nonempty_of_ncard_ne_zero (by omega)
    obtain ⟨p, hpS, hpB⟩ := hne
    rw [pointSphere_one_inr] at hpS
    exact ⟨p, hpB, hpS⟩
  let f : L → ↥X := fun l ↦
    ⟨(Classical.choose (hex l), l), (Classical.choose_spec (hex l)).1, trivial,
      (Classical.choose_spec (hex l)).2⟩
  have hf_inj : Function.Injective f := fun l₁ l₂ h ↦ congrArg (fun x ↦ x.1.2) h
  have hle : Nat.card L ≤ X.ncard := by
    rw [← Nat.card_coe_set_eq X]
    exact Nat.card_le_card_of_injective f hf_inj
  rw [natCard_lines_of_weak_even (P := P) (L := L) (m := m) (s := s) (t := t), hX,
    mul_comm B.ncard (t + 1)] at hle
  exact Nat.le_of_mul_le_mul_left hle (Nat.succ_pos t)

/-- Lemma `\label{smallC1}` (`main.tex` lines 464–474), divided quotient form:
`((s * t) ^ m - 1) / (s * t - 1) ≤ B.ncard`. -/
theorem pow_sub_one_div_le_ncard_of_blocks_lines [IsWeakGeneralizedPolygon P L (2 * m)]
    [HasPolygonOrder P L s t] {B : Set P}
    (hB : ∀ l : L, 1 ≤ (pointSphere P L 1 (Sum.inr l) ∩ B).ncard) :
    ((s * t) ^ m - 1) / (s * t - 1) ≤ B.ncard := by
  have hs : 1 ≤ s :=
    IsWeakGeneralizedPolygon.one_le_left (P := P) (L := L) (n := 2 * m) (s := s) (t := t)
  have ht : 1 ≤ t :=
    IsWeakGeneralizedPolygon.one_le_right (P := P) (L := L) (n := 2 * m) (s := s) (t := t)
  have hst : 1 ≤ s * t := Nat.succ_le_of_lt (Nat.mul_pos hs ht)
  exact (pow_sub_one_div_le_geomSum hst m).trans
    (geomSum_le_ncard_of_blocks_lines (m := m) (s := s) (t := t) hB)

/-- Lemma `\label{smallC}` (`main.tex` lines 480–491): every `𝒳`-blocking set `C` in a weak
generalised `(2 * m)`-gon of order `(s, t)` has cardinality at least `s + 1`. -/
theorem add_one_le_ncard_of_isXBlockingSet [IsWeakGeneralizedPolygon P L (2 * m)]
    [HasPolygonOrder P L s t] {C : Set P} (hC : IsXBlockingSet P L m C) :
    s + 1 ≤ C.ncard := by
  have : Finite P := finite_points_of_weak (P := P) (L := L) (n := 2 * m) (s := s) (t := t)
  have hm2 : 2 ≤ m := IsWeakGeneralizedPolygon.two_le_of_even (P := P) (L := L)
  have ht1 : 1 ≤ t :=
    IsWeakGeneralizedPolygon.one_le_right (P := P) (L := L) (n := 2 * m) (s := s) (t := t)
  by_contra hlt
  push Not at hlt
  have hblocks : ∀ l : L, 1 ≤ (pointSphere P L 1 (Sum.inr l) ∩ C).ncard := fun l ↦ by
    obtain ⟨v, -, hv_eq⟩ := exists_point_inter_pointBall_eq_inter_line (P := P) (L := L)
      (m := m) (s := s) (t := t) hlt (d := m - 1) (by omega) le_rfl l
    have hv_ne : (C ∩ pointBall P L (2 * ((m - 1 : ℕ) : ℤ)) (Sum.inl v)).Nonempty := by
      have heq : 2 * ((m - 1 : ℕ) : ℤ) = 2 * (m : ℤ) - 2 := by omega
      rw [heq]
      exact isXBlockingSet_iff.mp hC v
    rw [hv_eq, Set.inter_comm] at hv_ne
    exact hv_ne.ncard_pos
  have hsum := geomSum_le_ncard_of_blocks_lines (P := P) (L := L) (m := m) (s := s) (t := t) hblocks
  have hgeom_ge : s + 1 ≤ ∑ i ∈ Finset.range m, (s * t) ^ i := by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
    calc s + 1 ≤ s * t + 1 := Nat.add_le_add_right (Nat.le_mul_of_pos_right s ht1) 1
      _ ≤ ∑ i ∈ Finset.range (k + 2), (s * t) ^ i := by
        rw [Finset.sum_range_succ', Finset.sum_range_succ']
        simp only [pow_zero, zero_add, pow_one]
        omega
  omega

end BlockingSetBounds

end Papers.arxiv_2511_07697
