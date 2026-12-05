module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Berend, Michael D. Boshernitzan, "A
   cop-robber game on metric graphs", arXiv:2512.18468, https://arxiv.org/abs/2512.18468v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Daniel Berend and Michael D. Boshernitzan,
"A cop-robber game on metric graphs", arXiv:2512.18468 (v1), https://arxiv.org/abs/2512.18468v1.
Original paper copyright (c) 2025 Daniel Berend and Michael D. Boshernitzan, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See Papers/arxiv_2512_18468/README.md.
-/

public import Papers.arxiv_2512_18468.CombBasic

/-!
# Small Critical Speed Upper Bound on Comb (Centipede) Metric Graphs

This module builds on `Papers.arxiv_2512_18468.CombBasic` to formalize the piecewise $3$-star
clearing strategy and small critical-speed bound $s^*(B_k, \boldsymbol{\ell}) \le 3^+$ ($k \ge 3$)
from Daniel Berend and Michael D. Boshernitzan (`arXiv:2512.18468v1`, Sections 2 and 5):

1. **Cleared-prefix invariant and piecewise concatenation**: tracking robber confinement
   strictly beyond backbone vertex $v_i$ (`BeyondVertex`), concatenating finite-horizon
   $s$-Lipschitz cop schedules (`concatPath`, `seqPath`), and sweeping unit edges.
2. **Iterative $3$-star clearing along the backbone and critical speed bound**: concatenating the
   initial sweep $u_0 \to v_0 \to v_1$, $k - 2$ iterative $3$-star clearing blocks via
   `starThreeClearSchedule` at speed $s > 3$ followed by leaf/backbone sweeps, and the terminal
   sweep $v_{k-1} \to u_{k-1}$.

## Main declarations

- `hasWinningSpeed_combUnitGraph_of_three_lt`: every speed $s > 3$ is winning on `combUnitGraph k`
  for all $k \ge 3$.
- `criticalSpeed_combUnitGraph_le`: $s^*(B_k, \mathbf{1}) \le 3^+$ for all $k \ge 3$.
- `exists_combGraph_criticalSpeed_le_three_plus`: for every $k \ge 3$, there exist positive edge
  lengths $\boldsymbol{\ell}$ on $B_k$ such that $s^*(B_k, \boldsymbol{\ell}) \le 3^+$.

## Source correspondence

- `arXiv:2512.18468v1`, Section 2:
  `criticalSpeed_combUnitGraph_le`, `exists_combGraph_criticalSpeed_le_three_plus`.
- `arXiv:2512.18468v1`, Section 5 (`fig:comb-labeled`, proof of
  `\label{complex-graph-with-small-critical-speed}`): `hasWinningSpeed_combUnitGraph_of_three_lt`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2512_18468

open MetricGraph
open scoped Papers.arxiv_2512_18468

/-! ### 1. Cleared-Prefix Invariant Beyond Backbone Vertex $v_m$ -/

section BeyondVertex

private def BeyondVertex (k m : ℕ) : (combUnitGraph k).Point → Prop
  | .vertex (false, j) => m < j.1
  | .vertex (true, j) => m ≤ j.1
  | .edge (.inl j) _ => m ≤ j.1
  | .edge (.inr j) _ => m ≤ j.1
  | .ray r _ => r.elim

private lemma beyondVertex_one_of_combInitCoord_eq_one {k : ℕ} (hk : 2 ≤ k)
    {x : (combUnitGraph k).Point} (hx : combInitCoord k x = 1)
    (hne : x ≠ .vertex (false, ⟨1, by omega⟩)) : BeyondVertex k 1 x := by
  cases x with
  | vertex v =>
    rcases v with ⟨_ | _, j⟩ <;> simp only [combInitCoord_def, mkFun_vertex] at hx
    · split_ifs at hx with hj
      · norm_num at hx
      · exact Nat.lt_of_le_of_ne (by omega) fun heq ↦
          hne (congrArg Point.vertex (Prod.ext rfl (Fin.ext heq.symm)))
    · split_ifs at hx with hj; · norm_num at hx
      exact Nat.one_le_iff_ne_zero.mpr hj
  | edge e t =>
    cases e with
    | inl j =>
      have ht2 : t.1 < 1 := by simpa using t.2.2
      simp only [combInitCoord_def, mkFun_edge] at hx
      split_ifs at hx with hj; · linarith
      exact Nat.one_le_iff_ne_zero.mpr hj
    | inr j =>
      simp only [combInitCoord_def, mkFun_edge] at hx
      split_ifs at hx with hj; · linarith [t.2.1]
      exact Nat.one_le_iff_ne_zero.mpr hj
  | ray r _ => exact r.elim

private lemma combStarProj_ne_center_of_beyondVertex {k i : ℕ} {x : (combUnitGraph k).Point}
    (hx : BeyondVertex k i x) :
    combStarProj k i x ≠ .vertex none ∧
      starArmCoord (fun _ ↦ 1) (fun _ ↦ zero_lt_one) 2 (combStarProj k i x) = 0 := by
  let S3 := starGraph 3 (fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one)
  cases x with
  | vertex v =>
    rcases v with ⟨_ | _, j⟩ <;> simp only [BeyondVertex] at hx
    · simp only [combStarProj_def, mkFun_vertex, show ¬ j.1 < i by omega, show j.1 ≠ i by omega,
        ↓reduceIte, ne_eq, Point.vertex.injEq, reduceCtorEq, not_false_eq_true, true_and]
      exact starArmCoord_vertex_some_of_ne _ _ (by decide)
    · simp only [combStarProj_def, mkFun_vertex, show ¬ j.1 < i by omega, ↓reduceIte]
      split_ifs <;> exact ⟨by simp, starArmCoord_vertex_some_of_ne _ _ (by decide)⟩
  | edge e t =>
    cases e with
    | inl j =>
      simp only [BeyondVertex] at hx
      simp only [combStarProj_def, mkFun_edge, show ¬ j.1 + 1 < i by omega,
        show j.1 + 1 ≠ i by omega, ↓reduceIte]
      split_ifs
      · refine ⟨fun h ↦ ?_, starArmCoord_edgeMap_of_ne _ _ (by decide) _⟩
        have ht_mem : t.1 ∈ Set.Ioo 0 (S3.edgeLen 1) := by simpa [S3] using t.2
        rw [S3.edgeMap_of_mem_Ioo 1 ht_mem] at h; cases h
      · exact ⟨by simp, starArmCoord_vertex_some_of_ne _ _ (by decide)⟩
    | inr j =>
      simp only [BeyondVertex] at hx
      simp only [combStarProj_def, mkFun_edge, show ¬ j.1 < i by omega, ↓reduceIte]
      split_ifs
      · refine ⟨fun h ↦ ?_, starArmCoord_edgeMap_of_ne _ _ (by decide) _⟩
        have ht_mem : t.1 ∈ Set.Ioo 0 (S3.edgeLen 0) := by simpa [S3] using t.2
        rw [S3.edgeMap_of_mem_Ioo 0 ht_mem] at h; cases h
      · exact ⟨by simp, starArmCoord_vertex_some_of_ne _ _ (by decide)⟩
  | ray r _ => exact r.elim

private lemma combStarProj_eq_some_one_of_beyondVertex_succ {k i : ℕ}
    {x : (combUnitGraph k).Point} (hx : BeyondVertex k (i + 1) x) :
    combStarProj k i x = .vertex (some 1) := by
  cases x with
  | vertex v =>
    rcases v with ⟨_ | _, ⟨j, hj_lt⟩⟩ <;> simp only [BeyondVertex] at hx <;>
      simp [combStarProj_def, show ¬ j < i by omega, show j ≠ i by omega]
  | edge e _ =>
    cases e with
    | inl j =>
      rcases j with ⟨j, hj_lt⟩; simp only [BeyondVertex] at hx
      simp [combStarProj_def, show ¬ j + 1 < i by omega, show j + 1 ≠ i by omega,
        show j ≠ i by omega]
    | inr j =>
      rcases j with ⟨j, hj_lt⟩; simp only [BeyondVertex] at hx
      simp [combStarProj_def, show ¬ j < i by omega, show j ≠ i by omega]
  | ray r _ => exact r.elim

private lemma beyondVertex_succ_of_starArmCoord_one {k i : ℕ} (hi2 : i + 1 < k)
    {x : (combUnitGraph k).Point}
    (hx1 : starArmCoord (fun _ ↦ 1) (fun _ ↦ zero_lt_one) 1 (combStarProj k i x) = 1)
    (hne : x ≠ .vertex (false, ⟨i + 1, by omega⟩)) : BeyondVertex k (i + 1) x := by
  cases x with
  | vertex v =>
    rcases v with ⟨_ | _, j⟩ <;> simp only [combStarProj_def, mkFun_vertex] at hx1
    · split_ifs at hx1 with h1 h2
      · rw [starArmCoord_vertex_some_of_ne _ _ (by decide)] at hx1; norm_num at hx1
      · simp at hx1
      · exact Nat.lt_of_le_of_ne (by omega) fun heq ↦
          hne (congrArg Point.vertex (Prod.ext rfl (Fin.ext heq.symm)))
    · split_ifs at hx1 with h1 h2
      · rw [starArmCoord_vertex_some_of_ne _ _ (by decide)] at hx1; norm_num at hx1
      · rw [starArmCoord_vertex_some_of_ne _ _ (by decide)] at hx1; norm_num at hx1
      · exact show i + 1 ≤ j.1 by omega
  | edge e t =>
    cases e with
    | inl j =>
      have ht2 : t.1 < 1 := by simpa using t.2.2
      simp only [combStarProj_def, mkFun_edge] at hx1; split_ifs at hx1 with h1 h2 h3
      · rw [starArmCoord_vertex_some_of_ne _ _ (by decide)] at hx1; norm_num at hx1
      · rw [starArmCoord_edgeMap_of_ne _ _ (by decide) _] at hx1; norm_num at hx1
      · rw [starArmCoord_edgeMap_self _ _ 1 ⟨t.2.1.le, ht2.le⟩] at hx1; linarith
      · exact show i + 1 ≤ j.1 by omega
    | inr j =>
      simp only [combStarProj_def, mkFun_edge] at hx1; split_ifs at hx1 with h1 h2
      · rw [starArmCoord_vertex_some_of_ne _ _ (by decide)] at hx1; norm_num at hx1
      · rw [starArmCoord_edgeMap_of_ne _ _ (by decide) _] at hx1; norm_num at hx1
      · exact show i + 1 ≤ j.1 by omega
  | ray r _ => exact r.elim

private lemma combFinalCoord_pos_of_beyondVertex {k : ℕ} {x : (combUnitGraph k).Point}
    (hx : BeyondVertex k (k - 1) x) : 0 < combFinalCoord k x := by
  cases x with
  | vertex v =>
    rcases v with ⟨_ | _, j⟩ <;> simp only [BeyondVertex] at hx
    · exact absurd hx (by omega)
    · simp [combFinalCoord_def, show j.1 = k - 1 by omega]
  | edge e t =>
    cases e with
    | inl j => simp only [BeyondVertex] at hx; exact absurd hx (by omega)
    | inr j =>
      simp only [BeyondVertex] at hx; simp [combFinalCoord_def, show j.1 = k - 1 by omega, t.2.1]
  | ray r _ => exact r.elim

end BeyondVertex

/-! ### 2. Piecewise Concatenation and Phase Clearing Lemmas -/

section ConcatAndClearing

private noncomputable def concatPath {X : Type*} (T₁ : ℝ) (f₁ f₂ : ℝ → X) (t : ℝ) : X :=
  if t ≤ T₁ then f₁ t else f₂ (t - T₁)
private lemma concatPath_eq_left {X : Type*} {T₁ : ℝ} {f₁ f₂ : ℝ → X}
    {t : ℝ} (ht : t ≤ T₁) : concatPath T₁ f₁ f₂ t = f₁ t := by simp [concatPath, ht]
private lemma concatPath_eq_right {X : Type*} {T₁ : ℝ} {f₁ f₂ : ℝ → X}
    (hlink : f₁ T₁ = f₂ 0) {t : ℝ} (ht : T₁ ≤ t) : concatPath T₁ f₁ f₂ t = f₂ (t - T₁) := by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · simp [concatPath, hlink]
  · simp [concatPath, not_le.mpr hlt]

private lemma concatPath_lipschitz {X : Type*} [PseudoMetricSpace X] {s T₁ T₂ : ℝ}
    (hs : 0 ≤ s) (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂) {f₁ f₂ : ℝ → X}
    (hf₁ : LipschitzOnWith s.toNNReal f₁ (Set.Icc 0 T₁))
    (hf₂ : LipschitzOnWith s.toNNReal f₂ (Set.Icc 0 T₂)) (hlink : f₁ T₁ = f₂ 0) :
    LipschitzOnWith s.toNNReal (concatPath T₁ f₁ f₂) (Set.Icc 0 (T₁ + T₂)) := by
  have hd : ∀ t₁ ∈ Set.Icc 0 (T₁ + T₂), ∀ t₂ ∈ Set.Icc 0 (T₁ + T₂), t₁ ≤ t₂ →
      dist (concatPath T₁ f₁ f₂ t₁) (concatPath T₁ f₁ f₂ t₂) ≤ s * (t₂ - t₁) := by
    intro t₁ ht₁ t₂ ht₂ hle
    by_cases h2 : t₂ ≤ T₁
    · rw [concatPath_eq_left (hle.trans h2), concatPath_eq_left h2]
      have hd1 := hf₁.dist_le_mul t₁ ⟨ht₁.1, hle.trans h2⟩ t₂ ⟨ht₂.1, h2⟩
      rwa [Real.coe_toNNReal s hs, Real.dist_eq, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr hle)] at hd1
    by_cases h1 : t₁ ≤ T₁
    · rw [concatPath_eq_left h1, concatPath_eq_right hlink (le_of_not_ge h2)]
      have hd1 := hf₁.dist_le_mul t₁ ⟨ht₁.1, h1⟩ T₁ ⟨hT₁, le_rfl⟩
      rw [Real.coe_toNNReal s hs, Real.dist_eq, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr h1)] at hd1
      have hd2 := hf₂.dist_le_mul 0 ⟨le_rfl, hT₂⟩ (t₂ - T₁)
        ⟨sub_nonneg.mpr (le_of_not_ge h2), by linarith [ht₂.2]⟩
      rw [Real.coe_toNNReal s hs, Real.dist_eq, zero_sub, abs_neg,
        abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge h2))] at hd2
      have htri :
          dist (f₁ t₁) (f₂ (t₂ - T₁)) ≤ dist (f₁ t₁) (f₁ T₁) + dist (f₂ 0) (f₂ (t₂ - T₁)) := by
        simpa [hlink] using dist_triangle (f₁ t₁) (f₁ T₁) (f₂ (t₂ - T₁))
      linarith
    · rw [concatPath_eq_right hlink (le_of_not_ge h1),
        concatPath_eq_right hlink (le_of_not_ge h2)]
      have hd2 := hf₂.dist_le_mul (t₁ - T₁)
        ⟨sub_nonneg.mpr (le_of_not_ge h1), by linarith [ht₁.2]⟩ (t₂ - T₁)
        ⟨sub_nonneg.mpr (le_of_not_ge h2), by linarith [ht₂.2]⟩
      rwa [Real.coe_toNNReal s hs, Real.dist_eq,
        show t₁ - T₁ - (t₂ - T₁) = -(t₂ - t₁) by ring, abs_neg,
        abs_of_nonneg (sub_nonneg.mpr hle)] at hd2
  refine LipschitzOnWith.of_dist_le_mul fun t₁ ht₁ t₂ ht₂ ↦ ?_
  rw [Real.coe_toNNReal s hs, Real.dist_eq]
  rcases le_total t₁ t₂ with hle | hle
  · simpa [abs_sub_comm t₁ t₂, abs_of_nonneg (sub_nonneg.mpr hle)] using hd t₁ ht₁ t₂ ht₂ hle
  · rw [dist_comm, abs_of_nonneg (sub_nonneg.mpr hle)]; exact hd t₂ ht₂ t₁ ht₁ hle

private noncomputable def seqDuration (d : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | m + 1 => seqDuration d m + d m
private lemma seqDuration_nonneg {d : ℕ → ℝ} {n : ℕ} (hd : ∀ m, m < n → 0 ≤ d m) :
    0 ≤ seqDuration d n := by
  induction n with
  | zero => exact le_rfl
  | succ m ih =>
    exact add_nonneg (ih fun j hj ↦ hd j (Nat.lt_succ_of_lt hj)) (hd m (Nat.lt_succ_self m))
private noncomputable def seqPath {X : Type*} (d : ℕ → ℝ) (f : ℕ → ℝ → X) (x₀ : X) : ℕ → ℝ → X
  | 0 => fun _ ↦ x₀
  | m + 1 => concatPath (seqDuration d m) (seqPath d f x₀ m) (f m)

private lemma seqPath_end {X : Type*} (d : ℕ → ℝ) (f : ℕ → ℝ → X) (x₀ : X) (n : ℕ)
    (hd : ∀ m, m < n → 0 ≤ d m) (h0 : n = 0 ∨ f 0 0 = x₀)
    (hlink : ∀ m, m + 1 < n → f m (d m) = f (m + 1) 0) :
    seqPath d f x₀ n (seqDuration d n) = if n = 0 then x₀ else f (n - 1) (d (n - 1)) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [seqPath, seqDuration, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel]
    have hprev := ih (fun j hj ↦ hd j (Nat.lt_succ_of_lt hj))
      (match m with | 0 => Or.inl rfl | _ + 1 => Or.inr (h0.resolve_left (by omega)))
      (fun j hj ↦ hlink j (Nat.lt_succ_of_lt hj))
    have hjoin : seqPath d f x₀ m (seqDuration d m) = f m 0 := by
      rw [hprev]; rcases m with _ | m'
      · simpa using (h0.resolve_left (by omega)).symm
      · simpa using hlink m' (Nat.lt_succ_self _)
    rw [concatPath_eq_right hjoin (le_add_of_nonneg_right (hd m (Nat.lt_succ_self m))),
      add_sub_cancel_left]

private lemma seqPath_lipschitz {X : Type*} [PseudoMetricSpace X] {s : ℝ} (hs : 0 ≤ s)
    (d : ℕ → ℝ) (f : ℕ → ℝ → X) (x₀ : X) (n : ℕ) (hd : ∀ m, m < n → 0 ≤ d m)
    (hlip : ∀ m, m < n → LipschitzOnWith s.toNNReal (f m) (Set.Icc 0 (d m)))
    (h0 : n = 0 ∨ f 0 0 = x₀) (hlink : ∀ m, m + 1 < n → f m (d m) = f (m + 1) 0) :
    LipschitzOnWith s.toNNReal (seqPath d f x₀ n) (Set.Icc 0 (seqDuration d n)) := by
  induction n with
  | zero =>
    change LipschitzOnWith s.toNNReal (fun _ ↦ x₀) (Set.Icc 0 0)
    exact LipschitzOnWith.of_dist_le_mul fun _ _ _ _ ↦ by simp only [dist_self]; positivity
  | succ m ih =>
    have h0m : m = 0 ∨ f 0 0 = x₀ :=
      match m with | 0 => Or.inl rfl | _ + 1 => Or.inr (h0.resolve_left (by omega))
    have hm_lip := ih (fun j hj ↦ hd j (Nat.lt_succ_of_lt hj))
      (fun j hj ↦ hlip j (Nat.lt_succ_of_lt hj)) h0m (fun j hj ↦ hlink j (Nat.lt_succ_of_lt hj))
    have hprev := seqPath_end d f x₀ m (fun j hj ↦ hd j (Nat.lt_succ_of_lt hj)) h0m
      (fun j hj ↦ hlink j (Nat.lt_succ_of_lt hj))
    have hjoin : seqPath d f x₀ m (seqDuration d m) = f m 0 := by
      rw [hprev]; rcases m with _ | m'
      · simpa using (h0.resolve_left (by omega)).symm
      · simpa using hlink m' (Nat.lt_succ_self _)
    exact concatPath_lipschitz hs (seqDuration_nonneg fun j hj ↦ hd j (Nat.lt_succ_of_lt hj))
      (hd m (Nat.lt_succ_self m)) hm_lip (hlip m (Nat.lt_succ_self m)) hjoin

private lemma seqPath_eq_step {X : Type*} (d : ℕ → ℝ) (f : ℕ → ℝ → X) (x₀ : X)
    {m n : ℕ} (hm : m < n) (hd : ∀ j, j < n → 0 ≤ d j)
    (h0 : n = 0 ∨ f 0 0 = x₀) (hlink : ∀ j, j + 1 < n → f j (d j) = f (j + 1) 0)
    {t : ℝ} (ht : t ∈ Set.Icc (seqDuration d m) (seqDuration d m + d m)) :
    seqPath d f x₀ n t = f m (t - seqDuration d m) := by
  induction n with
  | zero => exact absurd hm (Nat.not_lt_zero m)
  | succ k ih =>
    have h0k : k = 0 ∨ f 0 0 = x₀ :=
      match k with | 0 => Or.inl rfl | _ + 1 => Or.inr (h0.resolve_left (by omega))
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
    · have hle : seqDuration d m + d m ≤ seqDuration d k := by
        have : ∀ q, m < q → q ≤ k → seqDuration d m + d m ≤ seqDuration d q := fun q hmq hqk ↦ by
          induction q with
          | zero => exact absurd hmq (Nat.not_lt_zero m)
          | succ q' ihq =>
            rcases Nat.lt_succ_iff_lt_or_eq.mp hmq with hq' | rfl
            · dsimp only [seqDuration]
              linarith [ihq hq' (Nat.le_of_succ_le hqk), hd q' (by omega)]
            · exact le_rfl
        exact this k hlt le_rfl
      rw [seqPath, concatPath_eq_left (ht.2.trans hle)]
      exact ih hlt (fun j hj ↦ hd j (Nat.lt_succ_of_lt hj)) h0k
        (fun j hj ↦ hlink j (Nat.lt_succ_of_lt hj))
    · have hprev := seqPath_end d f x₀ m (fun j hj ↦ hd j (Nat.lt_succ_of_lt hj)) h0k
        (fun j hj ↦ hlink j (Nat.lt_succ_of_lt hj))
      have hjoin : seqPath d f x₀ m (seqDuration d m) = f m 0 := by
        rw [hprev]; rcases m with _ | m'
        · simpa using (h0.resolve_left (by omega)).symm
        · simpa using hlink m' (Nat.lt_succ_self _)
      exact concatPath_eq_right hjoin ht.1

private lemma seqPath_invariant_or_capture {X : Type*} (d : ℕ → ℝ) (f : ℕ → ℝ → X) (x₀ : X)
    (n : ℕ) (hd : ∀ m, m < n → 0 ≤ d m)
    (h0 : n = 0 ∨ f 0 0 = x₀) (hlink : ∀ m, m + 1 < n → f m (d m) = f (m + 1) 0)
    (P : ℕ → X → Prop) {g : ℝ → X} (hP0 : P 0 (g 0))
    (hstep : ∀ m, m < n → P m (g (seqDuration d m)) →
      (∃ u ∈ Set.Icc 0 (d m), f m u = g (seqDuration d m + u)) ∨
        P (m + 1) (g (seqDuration d m + d m))) :
    (∃ t ∈ Set.Icc 0 (seqDuration d n), seqPath d f x₀ n t = g t) ∨
      P n (g (seqDuration d n)) := by
  induction n with
  | zero => exact Or.inr hP0
  | succ k ih =>
    have hdk := fun j hj ↦ hd j (Nat.lt_succ_of_lt hj)
    have h0k : k = 0 ∨ f 0 0 = x₀ :=
      match k with | 0 => Or.inl rfl | _ + 1 => Or.inr (h0.resolve_left (by omega))
    rcases ih hdk h0k (fun j hj ↦ hlink j (Nat.lt_succ_of_lt hj))
      (fun m hm ↦ hstep m (Nat.lt_succ_of_lt hm)) with ⟨t, ht, hcap⟩ | hPk
    · refine Or.inl ⟨t, ⟨ht.1, ht.2.trans
        (by dsimp [seqDuration]; linarith [hd k (Nat.lt_succ_self k)])⟩, ?_⟩
      simpa [seqPath, concatPath_eq_left ht.2] using hcap
    · rcases hstep k (Nat.lt_succ_self k) hPk with ⟨u, hu, hcap⟩ | hPsucc
      · have ht_mem : seqDuration d k + u ∈ Set.Icc (seqDuration d k) (seqDuration d k + d k) :=
          ⟨by linarith [hu.1], by linarith [hu.2]⟩
        refine Or.inl ⟨seqDuration d k + u, ⟨add_nonneg (seqDuration_nonneg hdk) hu.1,
          by dsimp [seqDuration]; linarith [hu.2]⟩, ?_⟩
        rw [seqPath_eq_step d f x₀ (Nat.lt_succ_self k) hd h0 hlink ht_mem, add_sub_cancel_left]
        exact hcap
      · exact Or.inr hPsucc

private noncomputable def combEdgeFwd (k : ℕ) (e : Fin (k - 1) ⊕ Fin k) (s u : ℝ) :
    (combUnitGraph k).Point := (combUnitGraph k).edgeMap e (s * u)
private lemma combEdgeFwd_zero (k : ℕ) (e : Fin (k - 1) ⊕ Fin k) (s : ℝ) :
    combEdgeFwd k e s 0 = .vertex ((combUnitGraph k).src e) := by simp [combEdgeFwd]
private lemma combEdgeFwd_inv (k : ℕ) (e : Fin (k - 1) ⊕ Fin k) {s : ℝ} (hs : 0 < s) :
    combEdgeFwd k e s (1 / s) = .vertex ((combUnitGraph k).tgt e) := by
  have hlen : (combUnitGraph k).edgeLen e = 1 := by cases e <;> simp
  rw [combEdgeFwd, mul_div_cancel₀ _ hs.ne', ← hlen, (combUnitGraph k).edgeMap_edgeLen]
private lemma lipschitzWith_combEdgeFwd (k : ℕ) (e : Fin (k - 1) ⊕ Fin k) {s : ℝ} (hs : 0 ≤ s) :
    LipschitzWith s.toNNReal (combEdgeFwd k e s) :=
  LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ by
    rw [Real.coe_toNNReal s hs, Real.dist_eq]
    exact ((combUnitGraph k).dist_edgeMap_le e (s * t₁) (s * t₂)).trans_eq
      (by rw [abs_sub_comm, ← mul_sub, abs_mul, abs_of_nonneg hs])

private noncomputable def combEdgeBwd (k : ℕ) (e : Fin (k - 1) ⊕ Fin k) (s u : ℝ) :
    (combUnitGraph k).Point := (combUnitGraph k).edgeMap e (1 - s * u)
private lemma combEdgeBwd_zero (k : ℕ) (e : Fin (k - 1) ⊕ Fin k) (s : ℝ) :
    combEdgeBwd k e s 0 = .vertex ((combUnitGraph k).tgt e) := by
  have hlen : (combUnitGraph k).edgeLen e = 1 := by cases e <;> simp
  simp [combEdgeBwd, ← hlen]
private lemma combEdgeBwd_inv (k : ℕ) (e : Fin (k - 1) ⊕ Fin k) {s : ℝ} (hs : 0 < s) :
    combEdgeBwd k e s (1 / s) = .vertex ((combUnitGraph k).src e) := by
  rw [combEdgeBwd, mul_div_cancel₀ _ hs.ne', sub_self, (combUnitGraph k).edgeMap_zero]
private lemma lipschitzWith_combEdgeBwd (k : ℕ) (e : Fin (k - 1) ⊕ Fin k) {s : ℝ} (hs : 0 ≤ s) :
    LipschitzWith s.toNNReal (combEdgeBwd k e s) :=
  LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ by
    rw [Real.coe_toNNReal s hs, Real.dist_eq]
    exact ((combUnitGraph k).dist_edgeMap_le e (1 - s * t₁) (1 - s * t₂)).trans_eq
      (by rw [show 1 - s * t₂ - (1 - s * t₁) = s * (t₁ - t₂) by ring, abs_mul, abs_of_nonneg hs])

private noncomputable def combEdgeExcursion (k : ℕ) (e : Fin (k - 1) ⊕ Fin k) (s u : ℝ) :
    (combUnitGraph k).Point := (combUnitGraph k).edgeMap e (s * min u (2 / s - u))
private lemma combEdgeExcursion_zero (k : ℕ) (e : Fin (k - 1) ⊕ Fin k) {s : ℝ} (hs : 0 < s) :
    combEdgeExcursion k e s 0 = .vertex ((combUnitGraph k).src e) := by
  simp [combEdgeExcursion, min_eq_left (div_nonneg zero_le_two hs.le)]
private lemma combEdgeExcursion_two_div (k : ℕ) (e : Fin (k - 1) ⊕ Fin k) {s : ℝ} (hs : 0 < s) :
    combEdgeExcursion k e s (2 / s) = .vertex ((combUnitGraph k).src e) := by
  simp [combEdgeExcursion, min_eq_right (div_nonneg zero_le_two hs.le)]
private lemma combEdgeExcursion_eq_fwd (k : ℕ) (e : Fin (k - 1) ⊕ Fin k) {s u : ℝ}
    (hu : u ≤ 1 / s) : combEdgeExcursion k e s u = combEdgeFwd k e s u := by
  have h21 : (2 / s : ℝ) = 2 * (1 / s) := by ring
  simp [combEdgeExcursion, combEdgeFwd, min_eq_left (show u ≤ 2 / s - u by linarith)]
private lemma lipschitzWith_combEdgeExcursion (k : ℕ) (e : Fin (k - 1) ⊕ Fin k) {s : ℝ}
    (hs : 0 ≤ s) : LipschitzWith s.toNNReal (combEdgeExcursion k e s) :=
  LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ by
    rw [Real.coe_toNNReal s hs, Real.dist_eq]
    calc dist (combEdgeExcursion k e s t₁) (combEdgeExcursion k e s t₂)
        ≤ |s * min t₂ (2 / s - t₂) - s * min t₁ (2 / s - t₁)| :=
          (combUnitGraph k).dist_edgeMap_le e _ _
      _ = s * |min t₂ (2 / s - t₂) - min t₁ (2 / s - t₁)| := by
          rw [← mul_sub, abs_mul, abs_of_nonneg hs]
      _ ≤ s * |t₁ - t₂| := mul_le_mul_of_nonneg_left ((abs_min_sub_min_le_max _ _ _ _).trans_eq
          (by rw [show (2 / s - t₂) - (2 / s - t₁) = t₁ - t₂ by ring, abs_sub_comm t₂ t₁,
            max_self])) hs

private noncomputable def combInitPath (k : ℕ) (hk : 2 ≤ k) (s : ℝ) :
    ℝ → (combUnitGraph k).Point :=
  concatPath (1 / s) (combEdgeBwd k (.inr ⟨0, by omega⟩) s) (combEdgeFwd k (.inl ⟨0, by omega⟩) s)

private lemma combInitPath_capture_or_beyond {k : ℕ} (hk : 2 ≤ k) {s : ℝ} (hs : 0 < s)
    {g : ℝ → (combUnitGraph k).Point} (hg : ContinuousOn g (Set.Icc 0 (2 / s))) :
    (∃ t ∈ Set.Icc 0 (2 / s), combInitPath k hk s t = g t) ∨ BeyondVertex k 1 (g (2 / s)) := by
  by_cases hcap : ∃ t ∈ Set.Icc 0 (2 / s), combInitPath k hk s t = g t
  · exact Or.inl hcap
  right
  have h1s_pos : 0 < 1 / s := div_pos one_pos hs
  have h2s_eq : (2 / s : ℝ) = 2 * (1 / s) := by ring
  have h2s : 0 ≤ 2 / s := by linarith
  have hcont_c : ContinuousOn (fun t ↦ combInitCoord k (g t)) (Set.Icc 0 (2 / s)) :=
    (lipschitzWith_one_combInitCoord k).continuous.comp_continuousOn hg
  have hcont_φ : ContinuousOn (fun t ↦ (s * t - 1) - combInitCoord k (g t)) (Set.Icc 0 (2 / s)) :=
    ((continuous_const.mul continuous_id).sub continuous_const).continuousOn.sub hcont_c
  have hmem_end : 2 / s ∈ Set.Icc 0 (2 / s) := ⟨h2s, le_rfl⟩
  have hbd_end := combInitCoord_mem_Icc k (g (2 / s))
  by_cases hlt : combInitCoord k (g (2 / s)) < 1
  · exfalso
    have h0 : (s * 0 - 1) - combInitCoord k (g 0) ≤ 0 := by
      have := (combInitCoord_mem_Icc k (g 0)).1; linarith
    have hend : 0 < (s * (2 / s) - 1) - combInitCoord k (g (2 / s)) := by
      rw [mul_div_cancel₀ _ hs.ne']; linarith
    obtain ⟨t, ht, hφt⟩ := intermediate_value_Icc h2s hcont_φ ⟨h0, hend.le⟩
    have ht_lt : t < 2 / s := lt_of_le_of_ne ht.2 fun heq ↦ by rw [heq] at hφt; linarith
    have hc_eq : combInitCoord k (g t) = s * t - 1 := by linarith
    have hr1 : s * t - 1 < 1 := by
      have : s * t < s * (2 / s) := mul_lt_mul_of_pos_left ht_lt hs
      rw [mul_div_cancel₀ _ hs.ne'] at this; linarith
    have hgt := eq_edgeMap_init_of_combInitCoord_lt_one hk hr1 hc_eq
    have hft : combInitPath k hk s t =
        if s * t - 1 ≤ 0 then (combUnitGraph k).edgeMap (.inr ⟨0, by omega⟩) (-(s * t - 1))
        else (combUnitGraph k).edgeMap (.inl ⟨0, by omega⟩) (s * t - 1) := by
      by_cases hts : t ≤ 1 / s
      · have hle0 : s * t - 1 ≤ 0 := by
          have := mul_le_mul_of_nonneg_left hts hs.le
          rw [mul_div_cancel₀ _ hs.ne'] at this; linarith
        rw [combInitPath, concatPath_eq_left hts, ite_eq_left_iff.mpr fun h ↦ absurd hle0 h,
          combEdgeBwd]; congr 1; ring
      · have hgt0 : ¬ s * t - 1 ≤ 0 := by
          have := mul_lt_mul_of_pos_left (not_le.mp hts) hs
          rw [mul_div_cancel₀ _ hs.ne'] at this; linarith
        have hjoin : combEdgeBwd k (.inr ⟨0, by omega⟩) s (1 / s) =
            combEdgeFwd k (.inl ⟨0, by omega⟩) s 0 := by
          rw [combEdgeBwd_inv k _ hs, combEdgeFwd_zero]; rfl
        rw [combInitPath, concatPath_eq_right hjoin (not_le.mp hts).le,
          ite_eq_right_iff.mpr fun h ↦ absurd h hgt0, combEdgeFwd]
        congr 1; rw [mul_sub, mul_div_cancel₀ _ hs.ne']
    exact hcap ⟨t, ht, hft.trans hgt.symm⟩
  · have hc_eq : combInitCoord k (g (2 / s)) = 1 := le_antisymm hbd_end.2 (not_lt.mp hlt)
    have hjoin : combEdgeBwd k (.inr ⟨0, by omega⟩) s (1 / s) =
        combEdgeFwd k (.inl ⟨0, by omega⟩) s 0 := by
      rw [combEdgeBwd_inv k _ hs, combEdgeFwd_zero]; rfl
    have h12 : 1 / s ≤ 2 / s := by linarith
    have hf_end : combInitPath k hk s (2 / s) = .vertex (false, ⟨1, by omega⟩) := by
      rw [combInitPath, concatPath_eq_right hjoin h12,
        show 2 / s - 1 / s = 1 / s by ring, combEdgeFwd_inv k _ hs]; rfl
    exact beyondVertex_one_of_combInitCoord_eq_one hk hc_eq fun heq ↦
      hcap ⟨2 / s, hmem_end, hf_end.trans heq.symm⟩

private lemma combEdgeFwd_leaf_capture {k i : ℕ} (hi1 : 1 ≤ i) (hi2 : i + 1 < k) {s : ℝ}
    (hs : 0 < s) {g : ℝ → (combUnitGraph k).Point} (hg : ContinuousOn g (Set.Icc 0 (1 / s)))
    (hg0 : 0 < starArmCoord (fun _ ↦ 1) (fun _ ↦ zero_lt_one) 0 (combStarProj k i (g 0))) :
    ∃ t ∈ Set.Icc 0 (1 / s), combEdgeFwd k (.inr ⟨i, by omega⟩) s t = g t := by
  have h1s : 0 ≤ 1 / s := (div_pos one_pos hs).le
  have hcont_φ : ContinuousOn
      (fun t ↦ starArmCoord (fun _ ↦ 1) (fun _ ↦ zero_lt_one) 0 (combStarProj k i (g t)) - s * t)
      (Set.Icc 0 (1 / s)) :=
    (((continuous_starArmCoord (fun _ ↦ 1) (fun _ ↦ zero_lt_one) 0).comp
      (lipschitzWith_one_combStarProj k i).continuous).comp_continuousOn hg).sub
      (continuous_const.mul continuous_id).continuousOn
  have h0 : 0 < starArmCoord (fun _ ↦ 1) (fun _ ↦ zero_lt_one) 0 (combStarProj k i (g 0)) -
      s * 0 := by simpa using hg0
  have hend : starArmCoord (fun _ ↦ 1) (fun _ ↦ zero_lt_one) 0
      (combStarProj k i (g (1 / s))) - s * (1 / s) ≤ 0 := by
    rw [mul_div_cancel₀ _ hs.ne']
    linarith [starArmCoord_le_edgeLen (fun _ ↦ 1) (fun _ ↦ zero_lt_one) 0
      (combStarProj k i (g (1 / s)))]
  obtain ⟨t, ht, hφt⟩ := intermediate_value_Icc' h1s hcont_φ ⟨hend, h0.le⟩
  have ht_pos : 0 < t := lt_of_le_of_ne ht.1 fun heq ↦ by rw [← heq] at hφt; linarith
  have hst_le : s * t ≤ 1 := by
    have := mul_le_mul_of_nonneg_left ht.2 hs.le; rwa [mul_div_cancel₀ _ hs.ne'] at this
  exact ⟨t, ht, (eq_edgeMap_leaf_of_starArmCoord_zero hi1 hi2 (mul_pos hs ht_pos) hst_le
    (sub_eq_zero.mp hφt)).symm⟩

private lemma combEdgeFwd_backbone_sweep {k i : ℕ} (hi1 : 1 ≤ i) (hi2 : i + 1 < k) {s : ℝ}
    (hs : 0 < s) {g : ℝ → (combUnitGraph k).Point} (hg : ContinuousOn g (Set.Icc 0 (1 / s)))
    (hg0 : 0 < starArmCoord (fun _ ↦ 1) (fun _ ↦ zero_lt_one) 1 (combStarProj k i (g 0))) :
    (∃ t ∈ Set.Icc 0 (1 / s), combEdgeFwd k (.inl ⟨i, by omega⟩) s t = g t) ∨
      BeyondVertex k (i + 1) (g (1 / s)) := by
  by_cases hcap : ∃ t ∈ Set.Icc 0 (1 / s), combEdgeFwd k (.inl ⟨i, by omega⟩) s t = g t
  · exact Or.inl hcap
  right
  have h1s : 0 ≤ 1 / s := (div_pos one_pos hs).le
  have hcont_φ : ContinuousOn
      (fun t ↦ starArmCoord (fun _ ↦ 1) (fun _ ↦ zero_lt_one) 1 (combStarProj k i (g t)) - s * t)
      (Set.Icc 0 (1 / s)) :=
    (((continuous_starArmCoord (fun _ ↦ 1) (fun _ ↦ zero_lt_one) 1).comp
      (lipschitzWith_one_combStarProj k i).continuous).comp_continuousOn hg).sub
      (continuous_const.mul continuous_id).continuousOn
  have hbd := starArmCoord_le_edgeLen (fun _ ↦ 1) (fun _ ↦ zero_lt_one) 1
    (combStarProj k i (g (1 / s)))
  by_cases hlt : starArmCoord (fun _ ↦ 1) (fun _ ↦ zero_lt_one) 1
      (combStarProj k i (g (1 / s))) < 1
  · exfalso
    have h0 : 0 < starArmCoord (fun _ ↦ 1) (fun _ ↦ zero_lt_one) 1
        (combStarProj k i (g 0)) - s * 0 := by simpa using hg0
    have hend : starArmCoord (fun _ ↦ 1) (fun _ ↦ zero_lt_one) 1
        (combStarProj k i (g (1 / s))) - s * (1 / s) < 0 := by
      rw [mul_div_cancel₀ _ hs.ne']; linarith
    obtain ⟨t, ht, hφt⟩ := intermediate_value_Icc' h1s hcont_φ ⟨hend.le, h0.le⟩
    have ht_pos : 0 < t := lt_of_le_of_ne ht.1 fun heq ↦ by rw [← heq] at hφt; linarith
    have ht_lt : t < 1 / s := lt_of_le_of_ne ht.2 fun heq ↦ by rw [heq] at hφt; linarith
    have hc_eq : starArmCoord (fun _ ↦ 1) (fun _ ↦ zero_lt_one) 1 (combStarProj k i (g t)) =
        s * t := sub_eq_zero.mp hφt
    have hst_pos : 0 < s * t := mul_pos hs ht_pos
    have hst_lt : s * t < 1 := by
      have := mul_lt_mul_of_pos_left ht_lt hs; rwa [mul_div_cancel₀ _ hs.ne'] at this
    obtain ⟨hz_eq, hz_other⟩ := eq_edgeMap_starArmCoord_of_pos (fun _ ↦ 1) (fun _ ↦ zero_lt_one)
      (hc_eq ▸ hst_pos)
    have hz_lt : ∀ a : Fin 3, starArmCoord (fun _ ↦ 1) (fun _ ↦ zero_lt_one) a
        (combStarProj k i (g t)) < 1 := fun a ↦ by
      by_cases ha : a = 1; · subst ha; linarith
      rw [hz_other a ha]; exact zero_lt_one
    have hgt := eq_combStarIncl_of_combStarProj_eq hi1 hi2 hz_lt rfl
    rw [hz_eq, hc_eq, combStarIncl_edgeMap_one] at hgt
    exact hcap ⟨t, ht, hgt.symm⟩
  · have hc_eq : starArmCoord (fun _ ↦ 1) (fun _ ↦ zero_lt_one) 1
        (combStarProj k i (g (1 / s))) = 1 := le_antisymm hbd (not_lt.mp hlt)
    exact beyondVertex_succ_of_starArmCoord_one hi2 hc_eq fun heq ↦ by
      have hf_end : combEdgeFwd k (.inl ⟨i, by omega⟩) s (1 / s) =
          .vertex (false, ⟨i + 1, by omega⟩) := by rw [combEdgeFwd_inv k _ hs]; rfl
      exact hcap ⟨1 / s, ⟨h1s, le_rfl⟩, hf_end.trans heq.symm⟩

private lemma starThreeClearSchedule_armCoord_lt_one {s : ℝ} (hs : 3 < s) {N : ℤ}
    (hN_low : ((s - 1) / 2) ^ (N - 1) < 2 / s)
    {u : ℝ} (hu : u ∈ Set.Icc 0 (starScheduleTime ((s - 1) / 2) N)) (a : Fin 3) :
    starArmCoord (fun _ ↦ 1) (fun _ ↦ zero_lt_one) a
        (starThreeClearSchedule (fun _ ↦ 1) (fun _ ↦ zero_lt_one) hs u) < 1 := by
  let q := (s - 1) / 2
  have hq : 1 < q := by dsimp [q]; linarith
  have hs_pos : 0 < s := by linarith
  rcases eq_or_lt_of_le hu.1 with rfl | hu_pos
  · rw [starThreeClearSchedule_def, starGeometricSchedule_of_nonpos le_rfl _ _ _ le_rfl,
      starArmCoord_center]; exact zero_lt_one
  · obtain ⟨n, hn, _⟩ := existsUnique_mem_Ioc_starScheduleTime hq hu_pos
    have hn_lt_N : n < N := (strictMono_starScheduleTime hq).lt_iff_lt.mp (hn.1.trans_le hu.2)
    have hn_le : n ≤ N - 1 := by omega
    have hroot : starGrowthRoot 3 s = q := starGrowthRoot_three hs
    have hs' : 2 * ((3 : ℕ) : ℝ) - 3 < s := by norm_num; exact hs
    have hu_Icc : u ∈ Set.Icc (starScheduleTime (starGrowthRoot 3 s) n)
        (starScheduleTime (starGrowthRoot 3 s) (n + 1)) := by rw [hroot]; exact ⟨hn.1.le, hn.2⟩
    rw [starThreeClearSchedule_def,
      starGeometricSchedule_eq_starExcursion le_rfl _ _ hs' n hu_Icc, starExcursion_def, hroot]
    let r := s * min (u - starScheduleTime q n) (starScheduleTime q n + q ^ n - u)
    have hmin_le :
        min (u - starScheduleTime q n) (starScheduleTime q n + q ^ n - u) ≤ q ^ n / 2 := by
      have : (u - starScheduleTime q n) + (starScheduleTime q n + q ^ n - u) = q ^ n := by ring
      linarith [min_le_left (u - starScheduleTime q n) (starScheduleTime q n + q ^ n - u),
        min_le_right (u - starScheduleTime q n) (starScheduleTime q n + q ^ n - u)]
    have hqn_le : q ^ n ≤ q ^ (N - 1) := zpow_le_zpow_right₀ hq.le hn_le
    have hr_lt : r < 1 := calc
      r ≤ s * (q ^ n / 2) := mul_le_mul_of_nonneg_left hmin_le hs_pos.le
      _ ≤ s * (q ^ (N - 1) / 2) := mul_le_mul_of_nonneg_left (by linarith) hs_pos.le
      _ < s * ((2 / s) / 2) := mul_lt_mul_of_pos_left (by linarith [hN_low]) hs_pos
      _ = 1 := by field_simp
    by_cases ha : a = starActiveArm 3 le_rfl n
    · subst ha; rw [starArmCoord_edgeMap_self_clamp]
      exact max_lt zero_lt_one (lt_of_le_of_lt (min_le_right _ _) hr_lt)
    · rw [starArmCoord_edgeMap_of_ne _ _ (Ne.symm ha)]; exact zero_lt_one

private noncomputable def combStepTailDuration (s : ℝ) (N : ℤ) : ℝ :=
  if starActiveArm 3 le_rfl (N + 1) = 0 then 5 / s else 3 / s
private noncomputable def combStepTailPath (k i : ℕ) (hi2 : i + 1 < k) (s : ℝ) (N : ℤ) :
    ℝ → (combUnitGraph k).Point :=
  if starActiveArm 3 le_rfl (N + 1) = 0 then
    concatPath (2 / s) (combEdgeExcursion k (.inl ⟨i, by omega⟩) s)
      (concatPath (2 / s) (combEdgeExcursion k (.inr ⟨i, by omega⟩) s)
        (combEdgeFwd k (.inl ⟨i, by omega⟩) s))
  else
    concatPath (2 / s) (combEdgeExcursion k (.inr ⟨i, by omega⟩) s)
      (combEdgeFwd k (.inl ⟨i, by omega⟩) s)
private noncomputable def combStepDuration (s : ℝ) (N : ℤ) : ℝ :=
  starScheduleTime ((s - 1) / 2) N + combStepTailDuration s N
private noncomputable def combStepPath (k i : ℕ) (hi1 : 1 ≤ i) (hi2 : i + 1 < k)
    (s : ℝ) (hs : 3 < s) (N : ℤ) : ℝ → (combUnitGraph k).Point :=
  concatPath (starScheduleTime ((s - 1) / 2) N)
    (fun u ↦ combStarIncl k i hi1 hi2
      (starThreeClearSchedule (fun _ ↦ 1) (fun _ ↦ zero_lt_one) hs u))
    (combStepTailPath k i hi2 s N)

private lemma combStepTailPath_endpoints (k i : ℕ) (hi2 : i + 1 < k) {s : ℝ} (hs : 0 < s)
    (N : ℤ) :
    combStepTailPath k i hi2 s N 0 = .vertex (false, ⟨i, by omega⟩) ∧
      combStepTailPath k i hi2 s N (combStepTailDuration s N) =
        .vertex (false, ⟨i + 1, by omega⟩) := by
  have h1s_pos : 0 < 1 / s := div_pos one_pos hs
  have h2s_eq : (2 / s : ℝ) = 2 * (1 / s) := by ring
  have h3s_eq : (3 / s : ℝ) = 3 * (1 / s) := by ring
  have h5s_eq : (5 / s : ℝ) = 5 * (1 / s) := by ring
  have h2s : 0 ≤ 2 / s := by linarith
  have hlinl_src : combEdgeExcursion k (.inl ⟨i, by omega⟩) s (2 / s) =
      combEdgeExcursion k (.inr ⟨i, by omega⟩) s 0 := by
    rw [combEdgeExcursion_two_div k _ hs, combEdgeExcursion_zero k _ hs]; rfl
  have hinr_fwd : combEdgeExcursion k (.inr ⟨i, by omega⟩) s (2 / s) =
      combEdgeFwd k (.inl ⟨i, by omega⟩) s 0 := by
    rw [combEdgeExcursion_two_div k _ hs, combEdgeFwd_zero]; rfl
  have hlinl_tail : combEdgeExcursion k (.inl ⟨i, by omega⟩) s (2 / s) =
      concatPath (2 / s) (combEdgeExcursion k (.inr ⟨i, by omega⟩) s)
        (combEdgeFwd k (.inl ⟨i, by omega⟩) s) 0 := by rw [concatPath_eq_left h2s, hlinl_src]
  dsimp only [combStepTailPath, combStepTailDuration]; split_ifs
  · refine ⟨by rw [concatPath_eq_left h2s, combEdgeExcursion_zero k _ hs]; rfl, ?_⟩
    rw [concatPath_eq_right hlinl_tail (show 2 / s ≤ 5 / s by linarith),
      show 5 / s - 2 / s = 2 / s + 1 / s by ring,
      concatPath_eq_right hinr_fwd (show 2 / s ≤ 2 / s + 1 / s by linarith),
      add_sub_cancel_left, combEdgeFwd_inv k _ hs]; rfl
  · refine ⟨by rw [concatPath_eq_left h2s, combEdgeExcursion_zero k _ hs]; rfl, ?_⟩
    rw [concatPath_eq_right hinr_fwd (show 2 / s ≤ 3 / s by linarith),
      show 3 / s - 2 / s = 1 / s by ring, combEdgeFwd_inv k _ hs]; rfl

private lemma combStepTailPath_lipschitz (k i : ℕ) (hi2 : i + 1 < k) {s : ℝ} (hs : 0 < s)
    (N : ℤ) :
    LipschitzOnWith s.toNNReal (combStepTailPath k i hi2 s N)
      (Set.Icc 0 (combStepTailDuration s N)) := by
  have h1s_pos : 0 < 1 / s := div_pos one_pos hs
  have h2s : 0 ≤ 2 / s := (div_pos two_pos hs).le
  have hlinl_src : combEdgeExcursion k (.inl ⟨i, by omega⟩) s (2 / s) =
      combEdgeExcursion k (.inr ⟨i, by omega⟩) s 0 := by
    rw [combEdgeExcursion_two_div k _ hs, combEdgeExcursion_zero k _ hs]; rfl
  have hinr_fwd : combEdgeExcursion k (.inr ⟨i, by omega⟩) s (2 / s) =
      combEdgeFwd k (.inl ⟨i, by omega⟩) s 0 := by
    rw [combEdgeExcursion_two_div k _ hs, combEdgeFwd_zero]; rfl
  have hl_tail : LipschitzOnWith s.toNNReal
      (concatPath (2 / s) (combEdgeExcursion k (.inr ⟨i, by omega⟩) s)
        (combEdgeFwd k (.inl ⟨i, by omega⟩) s)) (Set.Icc 0 (3 / s)) := by
    rw [show (3 / s : ℝ) = 2 / s + 1 / s by ring]
    exact concatPath_lipschitz hs.le h2s h1s_pos.le
      (lipschitzWith_combEdgeExcursion k _ hs.le).lipschitzOnWith
      (lipschitzWith_combEdgeFwd k _ hs.le).lipschitzOnWith hinr_fwd
  dsimp only [combStepTailPath, combStepTailDuration]; split_ifs
  · rw [show (5 / s : ℝ) = 2 / s + 3 / s by ring]
    exact concatPath_lipschitz hs.le h2s (by positivity)
      (lipschitzWith_combEdgeExcursion k _ hs.le).lipschitzOnWith hl_tail
      (by simpa [concatPath_eq_left h2s] using hlinl_src)
  · exact hl_tail

private lemma combStepPath_endpoints (k i : ℕ) (hi1 : 1 ≤ i) (hi2 : i + 1 < k)
    {s : ℝ} (hs : 3 < s) (N : ℤ) :
    combStepPath k i hi1 hi2 s hs N 0 = .vertex (false, ⟨i, by omega⟩) ∧
      combStepPath k i hi1 hi2 s hs N (combStepDuration s N) =
        .vertex (false, ⟨i + 1, by omega⟩) := by
  have hs_pos : 0 < s := by linarith
  have haN_pos : 0 < starScheduleTime ((s - 1) / 2) N := starScheduleTime_pos (by linarith) N
  have hs' : 2 * ((3 : ℕ) : ℝ) - 3 < s := by norm_num; exact hs
  have haN_end : starThreeClearSchedule (fun _ ↦ 1) (fun _ ↦ zero_lt_one) hs
      (starScheduleTime ((s - 1) / 2) N) = .vertex none := by
    rw [starThreeClearSchedule_def, ← starGrowthRoot_three hs]
    exact starGeometricSchedule_scheduleTime le_rfl _ _ hs' N
  have haN_zero :
      starThreeClearSchedule (fun _ ↦ 1) (fun _ ↦ zero_lt_one) hs 0 = .vertex none := by
    rw [starThreeClearSchedule_def]; exact starGeometricSchedule_of_nonpos le_rfl _ _ hs' le_rfl
  obtain ⟨htail0, htail1⟩ := combStepTailPath_endpoints k i hi2 hs_pos N
  have hjoin : combStarIncl k i hi1 hi2
      (starThreeClearSchedule (fun _ ↦ 1) (fun _ ↦ zero_lt_one) hs
        (starScheduleTime ((s - 1) / 2) N)) = combStepTailPath k i hi2 s N 0 := by
    rw [haN_end, combStarIncl_vertex_none, htail0]
  have htail_nn : 0 ≤ combStepTailDuration s N := by
    dsimp [combStepTailDuration]; split_ifs <;> positivity
  refine ⟨by rw [combStepPath, concatPath_eq_left haN_pos.le, haN_zero, combStarIncl_vertex_none],
    by rw [combStepPath, combStepDuration, concatPath_eq_right hjoin
      (le_add_of_nonneg_right htail_nn), add_sub_cancel_left, htail1]⟩

private lemma combStepPath_lipschitz (k i : ℕ) (hi1 : 1 ≤ i) (hi2 : i + 1 < k)
    {s : ℝ} (hs : 3 < s) (N : ℤ) :
    LipschitzOnWith s.toNNReal (combStepPath k i hi1 hi2 s hs N)
      (Set.Icc 0 (combStepDuration s N)) := by
  have hs_pos : 0 < s := by linarith
  have haN_pos : 0 < starScheduleTime ((s - 1) / 2) N := starScheduleTime_pos (by linarith) N
  have hs' : 2 * ((3 : ℕ) : ℝ) - 3 < s := by norm_num; exact hs
  have hstar_lip : LipschitzOnWith s.toNNReal
      (fun u ↦ combStarIncl k i hi1 hi2
        (starThreeClearSchedule (fun _ ↦ 1) (fun _ ↦ zero_lt_one) hs u))
      (Set.Icc 0 (starScheduleTime ((s - 1) / 2) N)) :=
    LipschitzOnWith.of_dist_le_mul fun u₁ _ u₂ _ ↦ by
      rw [Real.coe_toNNReal s hs_pos.le, Real.dist_eq]
      have h1 := dist_combStarIncl_le k i hi1 hi2
        (starThreeClearSchedule (fun _ ↦ 1) (fun _ ↦ zero_lt_one) hs u₁)
        (starThreeClearSchedule (fun _ ↦ 1) (fun _ ↦ zero_lt_one) hs u₂)
      have h2 := (lipschitzWith_starGeometricSchedule le_rfl (fun _ ↦ 1) (fun _ ↦ zero_lt_one)
        hs').dist_le_mul u₁ u₂
      rw [Real.coe_toNNReal s hs_pos.le, Real.dist_eq] at h2; exact h1.trans h2
  have htail_nn : 0 ≤ combStepTailDuration s N := by
    dsimp [combStepTailDuration]; split_ifs <;> positivity
  refine concatPath_lipschitz hs_pos.le haN_pos.le htail_nn hstar_lip
    (combStepTailPath_lipschitz k i hi2 hs_pos N) ?_
  rw [starThreeClearSchedule_def, ← starGrowthRoot_three hs,
    starGeometricSchedule_scheduleTime le_rfl _ _ hs' N, combStarIncl_vertex_none,
    (combStepTailPath_endpoints k i hi2 hs_pos N).1]

private lemma combStepPath_capture_or_beyond {k i : ℕ} (hi1 : 1 ≤ i) (hi2 : i + 1 < k)
    {s : ℝ} (hs : 3 < s) {N : ℤ}
    (hN_low : ((s - 1) / 2) ^ (N - 1) < 2 / s) (hN_high : 2 / s ≤ ((s - 1) / 2) ^ N)
    {g : ℝ → (combUnitGraph k).Point}
    (hg : LipschitzOnWith 1 g (Set.Icc 0 (combStepDuration s N)))
    (hg0 : BeyondVertex k i (g 0)) :
    (∃ t ∈ Set.Icc 0 (combStepDuration s N), combStepPath k i hi1 hi2 s hs N t = g t) ∨
      BeyondVertex k (i + 1) (g (combStepDuration s N)) := by
  by_cases hcap : ∃ t ∈ Set.Icc 0 (combStepDuration s N), combStepPath k i hi1 hi2 s hs N t = g t
  · exact Or.inl hcap
  right
  have hs_pos : 0 < s := by linarith
  have h1s_pos : 0 < 1 / s := div_pos one_pos hs_pos
  have h2s_eq : (2 / s : ℝ) = 2 * (1 / s) := by ring
  have h3s_eq : (3 / s : ℝ) = 3 * (1 / s) := by ring
  have h4s_eq : (4 / s : ℝ) = 4 * (1 / s) := by ring
  have h5s_eq : (5 / s : ℝ) = 5 * (1 / s) := by ring
  let aN := starScheduleTime ((s - 1) / 2) N
  have haN_pos : 0 < aN := starScheduleTime_pos (by linarith) N
  have htail_nn : 0 ≤ combStepTailDuration s N := by
    dsimp [combStepTailDuration]; split_ifs <;> positivity
  have hsub_aN : Set.Icc 0 aN ⊆ Set.Icc 0 (combStepDuration s N) :=
    Set.Icc_subset_Icc_right (by dsimp [combStepDuration]; linarith)
  let gp : ℝ → (starGraph 3 (fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one)).Point :=
    fun u ↦ combStarProj k i (g u)
  have hgp_lip : LipschitzOnWith 1 gp (Set.Icc 0 aN) := LipschitzOnWith.mk_one fun u₁ hu₁ u₂ hu₂ ↦
    by simpa [Real.dist_eq] using
      (dist_combStarProj_le k i _ _).trans (hg.dist_le_mul u₁ (hsub_aN hu₁) u₂ (hsub_aN hu₂))
  obtain ⟨hgp0_ne, hgp0_last⟩ := combStarProj_ne_center_of_beyondVertex hg0
  have hmiss_star : ¬ ∃ u ∈ Set.Icc 0 aN,
      starThreeClearSchedule (fun _ ↦ 1) (fun _ ↦ zero_lt_one) hs u = gp u := by
    rintro ⟨u, hu, heq⟩
    have hgu := eq_combStarIncl_of_combStarProj_eq hi1 hi2
      (starThreeClearSchedule_armCoord_lt_one hs hN_low hu) heq.symm
    have hfu : combStepPath k i hi1 hi2 s hs N u = combStarIncl k i hi1 hi2
        (starThreeClearSchedule (fun _ ↦ 1) (fun _ ↦ zero_lt_one) hs u) := by
      rw [combStepPath, concatPath_eq_left hu.2]
    exact hcap ⟨u, hsub_aN hu, hfu.trans hgu.symm⟩
  rcases starThreeClearSchedule_clear_arm (fun _ ↦ 1) (fun _ ↦ zero_lt_one) hs N hgp_lip
      hgp0_ne hgp0_last with hcapS | ⟨⟨i_rob, ⟨hi_rob_lt, hstay⟩, _⟩, hclear⟩
  · exact absurd hcapS hmiss_star
  let gtail : ℝ → (combUnitGraph k).Point := fun t ↦ g (aN + t)
  have hgtail_lip : LipschitzOnWith 1 gtail (Set.Icc 0 (combStepTailDuration s N)) :=
    LipschitzOnWith.mk_one fun t₁ ht₁ t₂ ht₂ ↦ by
      have hd := hg.dist_le_mul (aN + t₁) ⟨by linarith [ht₁.1], by
          dsimp [combStepDuration]; linarith [ht₁.2]⟩
        (aN + t₂) ⟨by linarith [ht₂.1], by dsimp [combStepDuration]; linarith [ht₂.2]⟩
      simpa [Real.dist_eq, add_sub_add_left_eq_sub] using hd
  have hproj_lip : LipschitzOnWith 1 (fun t ↦ combStarProj k i (gtail t))
      (Set.Icc 0 (combStepTailDuration s N)) :=
    LipschitzOnWith.mk_one fun u₁ hu₁ u₂ hu₂ ↦ by
      simpa [Real.dist_eq] using
        (dist_combStarProj_le k i _ _).trans (hgtail_lip.dist_le_mul u₁ hu₁ u₂ hu₂)
  have hsub_tail : ∀ {u : ℝ}, u ∈ Set.Icc 0 (combStepTailDuration s N) →
      combStepPath k i hi1 hi2 s hs N (aN + u) = combStepTailPath k i hi2 s N u := fun {u} hu ↦ by
    have haN_end :
        starThreeClearSchedule (fun _ ↦ 1) (fun _ ↦ zero_lt_one) hs aN = .vertex none := by
      dsimp only [aN]; rw [starThreeClearSchedule_def, ← starGrowthRoot_three hs]
      exact starGeometricSchedule_scheduleTime le_rfl _ _ (by norm_num; exact hs) N
    have hjoin : combStarIncl k i hi1 hi2
        (starThreeClearSchedule (fun _ ↦ 1) (fun _ ↦ zero_lt_one) hs aN) =
        combStepTailPath k i hi2 s N 0 := by
      rw [haN_end, combStarIncl_vertex_none, (combStepTailPath_endpoints k i hi2 hs_pos N).1]
    rw [combStepPath, concatPath_eq_right hjoin (le_add_of_nonneg_right hu.1),
      add_sub_cancel_left]
  have hmiss_tail : ∀ t ∈ Set.Icc 0 (combStepTailDuration s N),
      combStepTailPath k i hi2 s N t ≠ gtail t := fun t ht heq ↦
    hcap ⟨aN + t, ⟨by linarith [ht.1], by dsimp [combStepDuration]; linarith [ht.2]⟩,
      (hsub_tail ht).trans heq⟩
  have hpos_aN : 0 < starArmCoord (fun _ ↦ 1) (fun _ ↦ zero_lt_one) i_rob
      (combStarProj k i (gtail 0)) := by simpa [gtail, gp, aN] using hstay aN ⟨haN_pos.le, le_rfl⟩
  have hcoord_lip_sub : ∀ (a : Fin 3) {u v : ℝ},
      u ∈ Set.Icc 0 (combStepTailDuration s N) → v ∈ Set.Icc 0 (combStepTailDuration s N) →
      u ≤ v →
      starArmCoord (fun _ ↦ 1) (fun _ ↦ zero_lt_one) a (combStarProj k i (gtail u)) -
        starArmCoord (fun _ ↦ 1) (fun _ ↦ zero_lt_one) a (combStarProj k i (gtail v)) ≤ v - u :=
    fun a _ _ hu hv huv ↦ starArmCoord_sub_le_of_lipschitzOnWith _ _ hproj_lip a hu hv huv
  have harm_lt : (starActiveArm 3 le_rfl (N + 1)).1 < 2 := starActiveArm_lt le_rfl (N + 1)
  have h2s : 0 ≤ 2 / s := by linarith
  have h1s : 0 ≤ 1 / s := h1s_pos.le
  have hlinl_src : combEdgeExcursion k (.inl ⟨i, by omega⟩) s (2 / s) =
      combEdgeExcursion k (.inr ⟨i, by omega⟩) s 0 := by
    rw [combEdgeExcursion_two_div k _ hs_pos, combEdgeExcursion_zero k _ hs_pos]; rfl
  have hinr_fwd : combEdgeExcursion k (.inr ⟨i, by omega⟩) s (2 / s) =
      combEdgeFwd k (.inl ⟨i, by omega⟩) s 0 := by
    rw [combEdgeExcursion_two_div k _ hs_pos, combEdgeFwd_zero]; rfl
  have hlinl_tail : combEdgeExcursion k (.inl ⟨i, by omega⟩) s (2 / s) =
      concatPath (2 / s) (combEdgeExcursion k (.inr ⟨i, by omega⟩) s)
        (combEdgeFwd k (.inl ⟨i, by omega⟩) s) 0 := by rw [concatPath_eq_left h2s, hlinl_src]
  have hi_cases : i_rob = 0 ∨ i_rob = 1 := by
    rcases i_rob with ⟨_ | _ | _, h⟩; · exact Or.inl rfl
    · exact Or.inr rfl
    · dsimp at hi_rob_lt; omega
  by_cases harm0 : starActiveArm 3 le_rfl (N + 1) = 0
  · have htd : combStepTailDuration s N = 5 / s := by simp [combStepTailDuration, harm0]
    rcases hi_cases with rfl | rfl
    · exfalso
      have hclear0 := hclear (by simpa [gtail, gp, aN, harm0] using hpos_aN)
      rw [harm0] at hclear0
      have h2s_gt : 2 / s < starArmCoord (fun _ ↦ 1) (fun _ ↦ zero_lt_one) 0
          (combStarProj k i (gtail 0)) :=
        hN_high.trans_lt (by simpa [gtail, gp, aN] using hclear0)
      have h2s_pos : 0 < starArmCoord (fun _ ↦ 1) (fun _ ↦ zero_lt_one) 0
          (combStarProj k i (gtail (2 / s))) := by
        linarith [hcoord_lip_sub 0 ⟨le_rfl, by rw [htd]; linarith⟩
          ⟨h2s, by rw [htd]; linarith⟩ h2s]
      have hg_cont : ContinuousOn (fun u ↦ gtail (2 / s + u)) (Set.Icc 0 (1 / s)) :=
        hgtail_lip.continuousOn.comp (continuous_const.add continuous_id).continuousOn
          (fun u hu ↦ ⟨by linarith [hu.1], by rw [htd]; linarith [hu.2]⟩)
      obtain ⟨u, hu, heq⟩ := combEdgeFwd_leaf_capture hi1 hi2 hs_pos hg_cont
        (by simpa only [add_zero] using h2s_pos)
      have hf_eq : combStepTailPath k i hi2 s N (2 / s + u) =
          combEdgeFwd k (.inr ⟨i, by omega⟩) s u := by
        dsimp only [combStepTailPath]; rw [ite_eq_left_iff.mpr fun h ↦ absurd harm0 h,
          concatPath_eq_right hlinl_tail (le_add_of_nonneg_right hu.1), add_sub_cancel_left,
          concatPath_eq_left (by linarith [hu.2]), combEdgeExcursion_eq_fwd k _ hu.2]
      exact hmiss_tail (2 / s + u) ⟨by linarith [hu.1], by rw [htd]; linarith [hu.2]⟩
        (hf_eq.trans heq)
    · have hg_cont1 : ContinuousOn gtail (Set.Icc 0 (1 / s)) :=
        hgtail_lip.continuousOn.mono (fun u hu ↦ ⟨hu.1, by rw [htd]; linarith [hu.2]⟩)
      have hmid1 : starArmCoord (fun _ ↦ 1) (fun _ ↦ zero_lt_one) 1
          (combStarProj k i (gtail (1 / s))) = 1 := by
        rcases combEdgeFwd_backbone_sweep hi1 hi2 hs_pos hg_cont1 hpos_aN with ⟨u, hu, heq⟩ | hbv
        · exfalso
          have hf_eq : combStepTailPath k i hi2 s N u =
              combEdgeFwd k (.inl ⟨i, by omega⟩) s u := by
            dsimp only [combStepTailPath]; rw [ite_eq_left_iff.mpr fun h ↦ absurd harm0 h,
              concatPath_eq_left (by linarith [hu.2]), combEdgeExcursion_eq_fwd k _ hu.2]
          exact hmiss_tail u ⟨hu.1, by rw [htd]; linarith [hu.2]⟩ (hf_eq.trans heq)
        · rw [combStarProj_eq_some_one_of_beyondVertex_succ hbv, starArmCoord_vertex_some_self]
      have h4s_pos : 0 < starArmCoord (fun _ ↦ 1) (fun _ ↦ zero_lt_one) 1
          (combStarProj k i (gtail (4 / s))) := by
        linarith [hcoord_lip_sub 1 ⟨h1s, by rw [htd]; linarith⟩
          ⟨by linarith, by rw [htd]; linarith⟩ (show 1 / s ≤ 4 / s by linarith),
          (div_lt_one hs_pos).mpr hs]
      have hg_cont2 : ContinuousOn (fun u ↦ gtail (4 / s + u)) (Set.Icc 0 (1 / s)) :=
        hgtail_lip.continuousOn.comp (continuous_const.add continuous_id).continuousOn
          (fun u hu ↦ ⟨by linarith [hu.1], by rw [htd]; linarith [hu.2]⟩)
      rcases combEdgeFwd_backbone_sweep hi1 hi2 hs_pos hg_cont2
          (by simpa only [add_zero] using h4s_pos) with ⟨u, hu, heq⟩ | hbv
      · exfalso
        have hf_eq : combStepTailPath k i hi2 s N (4 / s + u) =
            combEdgeFwd k (.inl ⟨i, by omega⟩) s u := by
          dsimp only [combStepTailPath]; rw [ite_eq_left_iff.mpr fun h ↦ absurd harm0 h,
            concatPath_eq_right hlinl_tail (show 2 / s ≤ 4 / s + u by linarith [hu.1]),
            show 4 / s + u - 2 / s = 2 / s + u by ring,
            concatPath_eq_right hinr_fwd (le_add_of_nonneg_right hu.1), add_sub_cancel_left]
        exact hmiss_tail (4 / s + u) ⟨by linarith [hu.1], by rw [htd]; linarith [hu.2]⟩
          (hf_eq.trans heq)
      · dsimp only [gtail, combStepDuration, aN] at hbv ⊢
        rwa [htd, show starScheduleTime ((s - 1) / 2) N + 5 / s =
          starScheduleTime ((s - 1) / 2) N + (4 / s + 1 / s) by ring]
  · have harm1 : starActiveArm 3 le_rfl (N + 1) = 1 := by
      rcases h : starActiveArm 3 le_rfl (N + 1) with ⟨_ | _ | _, _⟩; · exact absurd h harm0
      · rfl
      · rw [h] at harm_lt; dsimp at harm_lt; omega
    have htd : combStepTailDuration s N = 3 / s := by simp [combStepTailDuration, harm0]
    rcases hi_cases with rfl | rfl
    · exfalso
      have hg_cont : ContinuousOn gtail (Set.Icc 0 (1 / s)) :=
        hgtail_lip.continuousOn.mono (fun u hu ↦ ⟨hu.1, by rw [htd]; linarith [hu.2]⟩)
      obtain ⟨u, hu, heq⟩ := combEdgeFwd_leaf_capture hi1 hi2 hs_pos hg_cont hpos_aN
      have hf_eq : combStepTailPath k i hi2 s N u =
          combEdgeFwd k (.inr ⟨i, by omega⟩) s u := by
        dsimp only [combStepTailPath]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h harm0,
          concatPath_eq_left (by linarith [hu.2]), combEdgeExcursion_eq_fwd k _ hu.2]
      exact hmiss_tail u ⟨hu.1, by rw [htd]; linarith [hu.2]⟩ (hf_eq.trans heq)
    · have hclear1 := hclear (by simpa [gtail, gp, aN, harm1] using hpos_aN)
      rw [harm1] at hclear1
      have h2s_gt : 2 / s < starArmCoord (fun _ ↦ 1) (fun _ ↦ zero_lt_one) 1
          (combStarProj k i (gtail 0)) :=
        hN_high.trans_lt (by simpa [gtail, gp, aN] using hclear1)
      have h2s_pos : 0 < starArmCoord (fun _ ↦ 1) (fun _ ↦ zero_lt_one) 1
          (combStarProj k i (gtail (2 / s))) := by
        linarith [hcoord_lip_sub 1 ⟨le_rfl, by rw [htd]; linarith⟩
          ⟨h2s, by rw [htd]; linarith⟩ h2s]
      have hg_cont : ContinuousOn (fun u ↦ gtail (2 / s + u)) (Set.Icc 0 (1 / s)) :=
        hgtail_lip.continuousOn.comp (continuous_const.add continuous_id).continuousOn
          (fun u hu ↦ ⟨by linarith [hu.1], by rw [htd]; linarith [hu.2]⟩)
      rcases combEdgeFwd_backbone_sweep hi1 hi2 hs_pos hg_cont
          (by simpa only [add_zero] using h2s_pos) with ⟨u, hu, heq⟩ | hbv
      · exfalso
        have hf_eq : combStepTailPath k i hi2 s N (2 / s + u) =
            combEdgeFwd k (.inl ⟨i, by omega⟩) s u := by
          dsimp only [combStepTailPath]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h harm0,
            concatPath_eq_right hinr_fwd (le_add_of_nonneg_right hu.1), add_sub_cancel_left]
        exact hmiss_tail (2 / s + u) ⟨by linarith [hu.1], by rw [htd]; linarith [hu.2]⟩
          (hf_eq.trans heq)
      · dsimp only [gtail, combStepDuration, aN] at hbv ⊢
        rwa [htd, show starScheduleTime ((s - 1) / 2) N + 3 / s =
          starScheduleTime ((s - 1) / 2) N + (2 / s + 1 / s) by ring]

private lemma combFinal_leaf_capture {k : ℕ} (hk : 1 ≤ k) {s : ℝ} (hs : 0 < s)
    {g : ℝ → (combUnitGraph k).Point} (hg : ContinuousOn g (Set.Icc 0 (1 / s)))
    (hg0 : BeyondVertex k (k - 1) (g 0)) :
    ∃ t ∈ Set.Icc 0 (1 / s), combEdgeFwd k (.inr ⟨k - 1, by omega⟩) s t = g t := by
  have h1s : 0 ≤ 1 / s := (div_pos one_pos hs).le
  have hcont_φ : ContinuousOn (fun t ↦ combFinalCoord k (g t) - s * t) (Set.Icc 0 (1 / s)) :=
    ((lipschitzWith_one_combFinalCoord k).continuous.comp_continuousOn hg).sub
      (continuous_const.mul continuous_id).continuousOn
  have h0 : 0 < combFinalCoord k (g 0) - s * 0 := by
    simpa using combFinalCoord_pos_of_beyondVertex hg0
  have hend : combFinalCoord k (g (1 / s)) - s * (1 / s) ≤ 0 := by
    rw [mul_div_cancel₀ _ hs.ne']; linarith [combFinalCoord_le_one k (g (1 / s))]
  obtain ⟨t, ht, hφt⟩ := intermediate_value_Icc' h1s hcont_φ ⟨hend, h0.le⟩
  have ht_pos : 0 < t := lt_of_le_of_ne ht.1 fun heq ↦ by rw [← heq] at hφt; linarith
  exact ⟨t, ht, (eq_edgeMap_last_of_combFinalCoord_pos hk (mul_pos hs ht_pos)
    (sub_eq_zero.mp hφt)).symm⟩

end ConcatAndClearing

/-! ### 3. Small Critical Speed on Unit Comb Graphs ($s^*(B_k, \mathbf{1}) \le 3^+$) -/

section MainTheorem

/-- For every `k ≥ 3`, every speed `s > 3` is a winning cop speed on the unit comb graph
`combUnitGraph k`. -/
theorem hasWinningSpeed_combUnitGraph_of_three_lt {k : ℕ} (hk : 3 ≤ k) {s : ℝ} (hs : 3 < s) :
    HasWinningSpeed (combUnitGraph k) s := by
  have hs_pos : 0 < s := by linarith
  have h1s_pos : 0 < 1 / s := div_pos one_pos hs_pos
  have h2s_eq : (2 / s : ℝ) = 2 * (1 / s) := by ring
  let q := (s - 1) / 2
  have hq : 1 < q := by dsimp [q]; linarith
  obtain ⟨mN, hmN, _⟩ := existsUnique_mem_Ioc_starScheduleTime hq
    (div_pos (show 0 < 2 / s by linarith) (sub_pos.mpr hq))
  let N : ℤ := mN + 1
  have hN_low : q ^ (N - 1) < 2 / s := by
    rw [show N - 1 = mN by omega]; have hlt := hmN.1; rw [starScheduleTime_def] at hlt
    exact (div_lt_div_iff_of_pos_right (sub_pos.mpr hq)).mp hlt
  have hN_high : 2 / s ≤ q ^ N := by
    have hle := hmN.2; rw [starScheduleTime_def] at hle
    exact (div_le_div_iff_of_pos_right (sub_pos.mpr hq)).mp hle
  let T_step := combStepDuration s N
  have hT_step_nn : 0 ≤ T_step := by
    dsimp [T_step, combStepDuration, combStepTailDuration]
    have := starScheduleTime_pos hq N; split_ifs <;> positivity
  let d_loop : ℕ → ℝ := fun _ ↦ T_step
  let f_loop : ℕ → ℝ → (combUnitGraph k).Point := fun m ↦
    if hm : m + 2 < k then combStepPath k (m + 1) (by omega) hm s hs N
    else fun _ ↦ .vertex (false, ⟨1, by omega⟩)
  let x_v1 : (combUnitGraph k).Point := .vertex (false, ⟨1, by omega⟩)
  have hf0 : k - 2 = 0 ∨ f_loop 0 0 = x_v1 := by
    right; have hm : 0 + 2 < k := by omega
    simp only [f_loop, hm, ↓reduceDIte]; exact (combStepPath_endpoints k 1 (by omega) hm hs N).1
  have hlink_loop : ∀ m, m + 1 < k - 2 → f_loop m (d_loop m) = f_loop (m + 1) 0 := fun m hm ↦ by
    have hm1 : m + 2 < k := by omega
    have hm2 : (m + 1) + 2 < k := by omega
    simp only [f_loop, d_loop, hm1, hm2, ↓reduceDIte]; rw [(combStepPath_endpoints k (m + 1)
      (by omega) hm1 hs N).2, (combStepPath_endpoints k (m + 2) (by omega) hm2 hs N).1]
  have hlip_loop_step : ∀ m, m < k - 2 →
      LipschitzOnWith s.toNNReal (f_loop m) (Set.Icc 0 (d_loop m)) := fun m hm ↦ by
    have hm' : m + 2 < k := (by omega); simp only [f_loop, d_loop, hm', ↓reduceDIte]
    exact combStepPath_lipschitz k (m + 1) (by omega) hm' hs N
  let T_loop := seqDuration d_loop (k - 2)
  have hT_loop_nn : 0 ≤ T_loop := seqDuration_nonneg fun _ _ ↦ hT_step_nn
  let f_loop_full := seqPath d_loop f_loop x_v1 (k - 2)
  have hloop_end : f_loop_full T_loop = .vertex (false, ⟨k - 1, by omega⟩) := by
    dsimp only [f_loop_full, T_loop]
    rw [seqPath_end d_loop f_loop x_v1 (k - 2) (fun _ _ ↦ hT_step_nn) hf0 hlink_loop,
      ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
    have hm' : (k - 2 - 1) + 2 < k := by omega
    simp only [f_loop, d_loop, hm', ↓reduceDIte]; rw [(combStepPath_endpoints k
      (k - 2 - 1 + 1) (by omega) hm' hs N).2]; congr 2; ext; dsimp; omega
  let T₁ : ℝ := 2 / s
  have hT₁_nn : 0 ≤ T₁ := by dsimp [T₁]; linarith
  let T₂ : ℝ := T_loop + 1 / s
  have hT₂_nn : 0 ≤ T₂ := add_nonneg hT_loop_nn h1s_pos.le
  let f_tail := concatPath T_loop f_loop_full (combEdgeFwd k (.inr ⟨k - 1, by omega⟩) s)
  let f := concatPath T₁ (combInitPath k (by omega) s) f_tail
  have hjoin_tail : f_loop_full T_loop = combEdgeFwd k (.inr ⟨k - 1, by omega⟩) s 0 := by
    rw [hloop_end, combEdgeFwd_zero]; rfl
  have hjoin_a : combEdgeBwd k (.inr ⟨0, by omega⟩) s (1 / s) =
      combEdgeFwd k (.inl ⟨0, by omega⟩) s 0 := by
    rw [combEdgeBwd_inv k _ hs_pos, combEdgeFwd_zero]; rfl
  have hjoin_init : combInitPath k (by omega) s T₁ = f_tail 0 := by
    dsimp only [f_tail, T₁]
    rw [combInitPath, concatPath_eq_right hjoin_a (show 1 / s ≤ 2 / s by linarith),
      show 2 / s - 1 / s = 1 / s by ring, combEdgeFwd_inv k _ hs_pos,
      concatPath_eq_left hT_loop_nn]
    have h0 : 0 ∈ Set.Icc (seqDuration d_loop 0) (seqDuration d_loop 0 + d_loop 0) :=
      ⟨le_rfl, by simp [seqDuration, d_loop, hT_step_nn]⟩
    have heq := seqPath_eq_step d_loop f_loop x_v1 (by omega : 0 < k - 2)
      (fun _ _ ↦ hT_step_nn) hf0 hlink_loop h0
    have hm0 : 0 + 2 < k := by omega
    have hf_loop0 : f_loop_full 0 = x_v1 := by
      simpa [f_loop_full, f_loop, d_loop, seqDuration, hm0, ↓reduceDIte,
        (combStepPath_endpoints k 1 (by omega) hm0 hs N).1] using heq
    rw [hf_loop0]; rfl
  have hlip_init : LipschitzOnWith s.toNNReal (combInitPath k (by omega) s) (Set.Icc 0 T₁) := by
    rw [show T₁ = 1 / s + 1 / s by dsimp [T₁]; ring]
    exact concatPath_lipschitz hs_pos.le h1s_pos.le h1s_pos.le
      (lipschitzWith_combEdgeBwd k _ hs_pos.le).lipschitzOnWith
      (lipschitzWith_combEdgeFwd k _ hs_pos.le).lipschitzOnWith hjoin_a
  have hlip_tail : LipschitzOnWith s.toNNReal f_tail (Set.Icc 0 T₂) :=
    concatPath_lipschitz hs_pos.le hT_loop_nn h1s_pos.le
      (seqPath_lipschitz hs_pos.le d_loop f_loop x_v1 (k - 2) (fun _ _ ↦ hT_step_nn)
        hlip_loop_step hf0 hlink_loop)
      (lipschitzWith_combEdgeFwd k _ hs_pos.le).lipschitzOnWith hjoin_tail
  refine ⟨T₁ + T₂, f,
    isCopStrategy_iff_dist.mpr ⟨hs_pos.le, add_nonneg hT₁_nn hT₂_nn, fun t₁ ht₁ t₂ ht₂ ↦ by
      have hd := (concatPath_lipschitz hs_pos.le hT₁_nn hT₂_nn hlip_init hlip_tail
        hjoin_init).dist_le_mul t₁ ht₁ t₂ ht₂
      rwa [Real.coe_toNNReal s hs_pos.le, Real.dist_eq] at hd⟩, fun g hg ↦ ?_⟩
  have hsub₁ : Set.Icc 0 T₁ ⊆ Set.Icc 0 (T₁ + T₂) := Set.Icc_subset_Icc_right (by linarith)
  rcases combInitPath_capture_or_beyond (by omega : 2 ≤ k) hs_pos
      (hg.continuousOn.mono hsub₁) with ⟨t, ht, hcap⟩ | hbv₁
  · exact ⟨t, hsub₁ ht, (concatPath_eq_left ht.2).trans hcap⟩
  let g_loop : ℝ → (combUnitGraph k).Point := fun u ↦ g (T₁ + u)
  have hg_loop_lip : LipschitzOnWith 1 g_loop (Set.Icc 0 T_loop) :=
    LipschitzOnWith.mk_one fun u₁ hu₁ u₂ hu₂ ↦ by
      have hd := hg.dist_le (t₁ := T₁ + u₁) (t₂ := T₁ + u₂)
        ⟨by linarith [hu₁.1], by dsimp [T₂]; linarith [hu₁.2]⟩
        ⟨by linarith [hu₂.1], by dsimp [T₂]; linarith [hu₂.2]⟩
      rw [Real.dist_eq]; simpa only [g_loop, add_sub_add_left_eq_sub] using hd
  have hbv_init : BeyondVertex k (0 + 1) (g_loop 0) := by simpa [g_loop] using hbv₁
  have hstep_inv : ∀ m, m < k - 2 → BeyondVertex k (m + 1) (g_loop (seqDuration d_loop m)) →
      (∃ u ∈ Set.Icc 0 (d_loop m), f_loop m u = g_loop (seqDuration d_loop m + u)) ∨
        BeyondVertex k (m + 1 + 1) (g_loop (seqDuration d_loop m + d_loop m)) :=
    fun m hm hbv_m ↦ by
    have hm' : m + 2 < k := by omega
    let g_m : ℝ → (combUnitGraph k).Point := fun u ↦ g_loop (seqDuration d_loop m + u)
    have hsub_m : ∀ {u : ℝ}, u ∈ Set.Icc 0 (d_loop m) →
        seqDuration d_loop m + u ∈ Set.Icc 0 T_loop := fun {u} hu ↦ by
      refine ⟨add_nonneg (seqDuration_nonneg fun _ _ ↦ hT_step_nn) hu.1, ?_⟩
      have hmono : ∀ a b, a ≤ b → seqDuration d_loop a ≤ seqDuration d_loop b := fun a b hab ↦ by
        induction b with
        | zero => obtain rfl : a = 0 := (by omega); exact le_rfl
        | succ b' ihb =>
          rcases Nat.le_succ_iff.mp hab with hle | rfl
          · exact (ihb hle).trans (by dsimp [seqDuration]; linarith)
          · exact le_rfl
      have := hmono (m + 1) (k - 2) hm; dsimp [seqDuration] at this; linarith [hu.2]
    have hgm_lip : LipschitzOnWith 1 g_m (Set.Icc 0 T_step) :=
      LipschitzOnWith.mk_one fun u₁ hu₁ u₂ hu₂ ↦ by
        have hd := hg_loop_lip.dist_le_mul (seqDuration d_loop m + u₁) (hsub_m hu₁)
          (seqDuration d_loop m + u₂) (hsub_m hu₂)
        simpa [Real.dist_eq, add_sub_add_left_eq_sub] using hd
    simpa [f_loop, d_loop, hm', ↓reduceDIte, g_m, Nat.add_assoc] using
      combStepPath_capture_or_beyond (by omega : 1 ≤ m + 1) hm' hs hN_low hN_high hgm_lip
        (by simpa only [g_m, add_zero] using hbv_m)
  rcases seqPath_invariant_or_capture d_loop f_loop x_v1 (k - 2) (fun _ _ ↦ hT_step_nn)
      hf0 hlink_loop (fun m x ↦ BeyondVertex k (m + 1) x) hbv_init hstep_inv with
    ⟨u, hu, hcap⟩ | hbv_end
  · refine ⟨T₁ + u, ⟨by linarith [hu.1], by dsimp [T₂]; linarith [hu.2]⟩, ?_⟩
    dsimp only [f]; rw [concatPath_eq_right hjoin_init (le_add_of_nonneg_right hu.1),
      add_sub_cancel_left]; dsimp only [f_tail, T_loop]; rw [concatPath_eq_left hu.2]; exact hcap
  have hbv_last : BeyondVertex k (k - 1) (g (T₁ + T_loop)) := by
    simpa [g_loop, show k - 2 + 1 = k - 1 by omega] using hbv_end
  have hcont_final : ContinuousOn (fun u ↦ g (T₁ + T_loop + u)) (Set.Icc 0 (1 / s)) :=
    hg.continuousOn.comp (continuous_const.add continuous_id).continuousOn
      (fun u hu ↦ ⟨by linarith [hu.1], by dsimp [T₂]; linarith [hu.2]⟩)
  obtain ⟨u, hu, hcap⟩ := combFinal_leaf_capture (by omega : 1 ≤ k) hs_pos hcont_final
    (by simpa only [add_zero] using hbv_last)
  refine ⟨T₁ + T_loop + u, ⟨by linarith [hu.1], by dsimp [T₂]; linarith [hu.2]⟩, ?_⟩
  dsimp only [f]; rw [show T₁ + T_loop + u = T₁ + (T_loop + u) by ring,
    concatPath_eq_right hjoin_init (le_add_of_nonneg_right (add_nonneg hT_loop_nn hu.1)),
    add_sub_cancel_left]; dsimp only [f_tail]
  rw [concatPath_eq_right hjoin_tail (le_add_of_nonneg_right hu.1), add_sub_cancel_left,
    ← show T₁ + T_loop + u = T₁ + (T_loop + u) by ring]; exact hcap

/-- For every `k ≥ 3`, the critical cop speed of the unit comb graph `combUnitGraph k` satisfies
$s^*(B_k, \mathbf{1}) \le 3^+$. -/
theorem criticalSpeed_combUnitGraph_le {k : ℕ} (hk : 3 ≤ k) :
    criticalSpeed (combUnitGraph k) ≤ ↑(CriticalSpeed.plus 3) :=
  criticalSpeed_le_plus_iff.mpr fun _ hs ↦ hasWinningSpeed_combUnitGraph_of_three_lt hk hs

/-- For every `k ≥ 3`, there exist positive backbone and leaf edge lengths on the comb graph $B_k$
whose critical cop speed satisfies $s^*(B_k, \boldsymbol{\ell}) \le 3^+$. -/
theorem exists_combGraph_criticalSpeed_le_three_plus {k : ℕ} (hk : 3 ≤ k) :
    ∃ (ℓPath : Fin (k - 1) → ℝ) (hℓPath : ∀ i, 0 < ℓPath i)
      (ℓLeaf : Fin k → ℝ) (hℓLeaf : ∀ j, 0 < ℓLeaf j),
      criticalSpeed (combGraph k ℓPath hℓPath ℓLeaf hℓLeaf) ≤ ↑(CriticalSpeed.plus 3) :=
  ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one, fun _ ↦ 1, fun _ ↦ zero_lt_one,
    criticalSpeed_combUnitGraph_le hk⟩

end MainTheorem

end Papers.arxiv_2512_18468
