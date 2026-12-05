module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daoji Huang, June Huh, Daniel Soskin,
   Botong Wang, "Bounded ratios for Lorentzian matrices", arXiv:2510.25030,
   https://arxiv.org/abs/2510.25030. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_25030.TreeMetrics
import Mathlib.Data.Nat.Log

/-! # Gromov Tree Approximation, Theorem B, and Hypermetric Bounded Ratios

This module completes the formalization of Section 3, Theorem B, and Corollary
1.6 (the hypermetric corollary) from Section 1 of *Bounded ratios for Lorentzian matrices*
(`arXiv:2510.25030v3`):

- **Gromov's tree approximation** (`gromov_tree_approximation_explicit`,
  `gromov_tree_approximation`): every `δ`-hyperbolic pseudometric `d` on `n > 0` points can be
  approximated from below by a `0`-hyperbolic metric `d'` satisfying
  `d i j - 2 ⌈log₂ n⌉ δ ≤ d' i j ≤ d i j`;
- **Finite multiplicative Hausdorff distance** (`finite_hausdorff_triangular_p_zero`,
  `finite_hausdorff_triangular_two_zero`): every matrix in `\underline{Δ}_n^+(𝕋_p)` (`p > 0`)
  admits a matrix in `\underline{Δ}_n^+(𝕋_0)` within two-sided multiplicative factor `e^c`;
- **Theorem B and `Δ_n^+(𝕋_p)` duality** (`reducedBoundedRatios_posTriangular_eq_dualCutCone`,
  `reducedBoundedRatios_posLorentzian_eq_dualCutCone`,
  `boundedRatios_posLorentzian_integral_fg`, `boundedRatios_posLorentzian_fg`): equality
  `\underline{\mathrm{BR}}(Δ_n^+(𝕋_p)) = \underline{\mathrm{BR}}(𝕃_n^+) = \mathrm{Cut}_n^\vee`
  for all `p ≥ 0`, and finite generation of `\mathrm{BR}(𝕃_n^+)` as an integral polyhedral cone;
- **Hypermetric bounded ratios** (`hypermetric_int_mem_dualCutCone`,
  `hypermetric_int_mem_reducedBoundedRatios`): Corollary 1.6 inherits `h : Fin n → ℤ` from the
  standing sentence (`BoundedRatios_revision.tex:419`), and `hypermetric_real_counterexample`
  confirms that integrality of `h` is necessary.

All results are proved under standard Lean axioms.

## Main declarations

- `gromov_tree_approximation_explicit`, `gromov_tree_approximation`
- `finite_hausdorff_triangular_p_zero`, `finite_hausdorff_triangular_two_zero`
- `reducedBoundedRatios_posTriangular_eq_dualCutCone`,
  `reducedBoundedRatios_posLorentzian_eq_dualCutCone`,
  `boundedRatios_posLorentzian_integral_fg`, `boundedRatios_posLorentzian_fg`
- `hypermetric_int_mem_dualCutCone`, `hypermetric_int_mem_reducedBoundedRatios`,
  `hypermetric_real_counterexample`

## Source correspondence

- Section 1 (`arXiv:2510.25030v3`): Theorem B
  (`reducedBoundedRatios_posLorentzian_eq_dualCutCone`,
  `boundedRatios_posLorentzian_integral_fg`, `boundedRatios_posLorentzian_fg`),
  `\underline{\mathrm{BR}}(Δ_n^+(𝕋_0)) = \underline{\mathrm{BR}}(𝕃_n^+) =
  \underline{\mathrm{BR}}(Δ_n^+(𝕋_p))` (`reducedBoundedRatios_posTriangular_eq_dualCutCone`),
  and Corollary 1.6 (`hypermetric_int_mem_dualCutCone`,
  `hypermetric_int_mem_reducedBoundedRatios`, inheriting `h : Fin n → ℤ` from
  `BoundedRatios_revision.tex:419`, with sharpness witness `hypermetric_real_counterexample`).
- Section 3 (`arXiv:2510.25030v3`): Proposition 3.3
  (`gromov_tree_approximation`, `gromov_tree_approximation_explicit`).
- Section 3 (`arXiv:2510.25030v3`): Corollary 3.4
  (`finite_hausdorff_triangular_p_zero`, `finite_hausdorff_triangular_two_zero`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_25030

open Matrix Finset

/-! ### Gromov's Tree Approximation for `δ`-Hyperbolic Metrics -/

private noncomputable def chainGromov {n : ℕ} (g : Fin n → Fin n → ℝ) : ℕ → Fin n → Fin n → ℝ
  | 0, x, y => g x y
  | m + 1, x, y =>
      max (chainGromov g m x y) (⨆ z : Fin n, min (chainGromov g m x z) (chainGromov g m z y))

private lemma le_chainGromov_self {n : ℕ} (g : Fin n → Fin n → ℝ) (m : ℕ) (x y : Fin n) :
    g x y ≤ chainGromov g m x y := by
  induction m with
  | zero => exact le_rfl
  | succ _ ih => exact le_trans ih (le_max_left _ _)

private lemma chainGromov_symm {n : ℕ} {g : Fin n → Fin n → ℝ}
    (hg : ∀ a b, g a b = g b a) (m : ℕ) (x y : Fin n) :
    chainGromov g m x y = chainGromov g m y x := by
  induction m generalizing x y with
  | zero => exact hg x y
  | succ m ih =>
    simp only [chainGromov, ih x y]
    congr 1
    exact iSup_congr fun z ↦ by rw [ih x z, ih z y, min_comm]

private lemma chainGromov_le_bound {n : ℕ} (hn : 0 < n) {g : Fin n → Fin n → ℝ}
    {b : Fin n → ℝ} (hb : ∀ x y, g x y ≤ b x) (m : ℕ) (x y : Fin n) :
    chainGromov g m x y ≤ b x := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  induction m generalizing x y with
  | zero => exact hb x y
  | succ m ih =>
    exact max_le (ih x y) (ciSup_le fun z ↦ le_trans (min_le_left _ _) (ih x z))

private lemma chainGromov_le_add {n : ℕ} (hn : 0 < n) {g : Fin n → Fin n → ℝ} {δ : ℝ}
    (hδ : 0 ≤ δ) (hultra : ∀ x y z, min (g x z) (g z y) - δ ≤ g x y) (m : ℕ) (x y : Fin n) :
    chainGromov g m x y ≤ g x y + (m : ℝ) * δ := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  induction m generalizing x y with
  | zero => simp [chainGromov]
  | succ m ih =>
    simp only [chainGromov, Nat.cast_add, Nat.cast_one]
    refine max_le (by linarith [ih x y]) (ciSup_le fun z ↦ ?_)
    have h1 := ih x z
    have h2 := ih z y
    have h3 := hultra x y z
    rcases le_total (g x z) (g z y) with hle | hge
    · rw [min_eq_left hle] at h3
      have := min_le_left (chainGromov g m x z) (chainGromov g m z y)
      linarith
    · rw [min_eq_right hge] at h3
      have := min_le_right (chainGromov g m x z) (chainGromov g m z y)
      linarith

private def IsChainBound {n : ℕ} (g : Fin n → Fin n → ℝ) (x y : Fin n) (v : ℝ)
    (l : List (Fin n)) : Prop :=
  l.head? = some x ∧ l.getLast? = some y ∧ l.IsChain (fun a b ↦ v ≤ g a b)

private lemma IsChainBound.append_tail {n : ℕ} {g : Fin n → Fin n → ℝ}
    {x z y : Fin n} {v₁ v₂ : ℝ} {l₁ l₂ : List (Fin n)}
    (h₁ : IsChainBound g x z v₁ l₁) (h₂ : IsChainBound g z y v₂ l₂) :
    (l₁ ++ l₂.tail).length ≤ l₁.length + l₂.length - 1 ∧
      IsChainBound g x y (min v₁ v₂) (l₁ ++ l₂.tail) := by
  obtain ⟨hhead₁, hlast₁, hc₁⟩ := h₁
  obtain ⟨hhead₂, hlast₂, hc₂⟩ := h₂
  rcases l₂ with _ | ⟨w, t₂⟩
  · simp at hhead₂
  obtain rfl : w = z := Option.some.inj hhead₂
  have hne₁ : l₁ ≠ [] := by rintro rfl; simp at hhead₁
  simp only [List.tail_cons, List.length_append, List.length_cons]
  refine ⟨by omega, by rw [List.head?_append_of_ne_nil _ hne₁]; exact hhead₁, ?_, ?_⟩
  · rcases t₂ with _ | ⟨u, t₃⟩
    · simp only [List.append_nil]
      exact hlast₁.trans hlast₂
    · rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
      exact hlast₂
  · rw [List.isChain_append]
    refine ⟨hc₁.imp fun _ _ h ↦ le_trans (min_le_left _ _) h,
      (List.isChain_cons.mp hc₂).2.imp fun _ _ h ↦ le_trans (min_le_right _ _) h,
      fun a ha b hb ↦ ?_⟩
    rw [hlast₁, Option.mem_some_iff] at ha
    subst ha
    exact le_trans (min_le_right _ _) ((List.isChain_cons.mp hc₂).1 b hb)

private lemma exists_chainBound_of_chainGromov {n : ℕ} (hn : 0 < n) (g : Fin n → Fin n → ℝ)
    (m : ℕ) (x y : Fin n) :
    ∃ l : List (Fin n), l.length ≤ 2 ^ m + 1 ∧ IsChainBound g x y (chainGromov g m x y) l := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  induction m generalizing x y with
  | zero => exact ⟨[x, y], by simp, rfl, rfl, List.isChain_pair.mpr (by simp [chainGromov])⟩
  | succ m ih =>
    simp only [chainGromov]
    rcases le_total (chainGromov g m x y)
        (⨆ z : Fin n, min (chainGromov g m x z) (chainGromov g m z y)) with hle | hge
    · rw [max_eq_right hle]
      obtain ⟨z, hz⟩ := exists_eq_ciSup_of_finite
        (f := fun z : Fin n ↦ min (chainGromov g m x z) (chainGromov g m z y))
      rw [← hz]
      obtain ⟨l₁, _, hcb₁⟩ := ih x z
      obtain ⟨l₂, _, hcb₂⟩ := ih z y
      obtain ⟨hlen, hcb⟩ := hcb₁.append_tail hcb₂
      exact ⟨_, by rw [pow_succ']; omega, hcb⟩
    · rw [max_eq_left hge]
      obtain ⟨l, hlen, hcb⟩ := ih x y
      exact ⟨l, le_trans hlen
        (Nat.add_le_add_right (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ m)) 1), hcb⟩

private lemma isChainBound_le_chainGromov {n : ℕ} (hn : 0 < n) (g : Fin n → Fin n → ℝ) :
    ∀ {m : ℕ} {l : List (Fin n)} {x y : Fin n} {v : ℝ},
      l.length ≤ 2 ^ m + 1 → IsChainBound g x y v l → x ≠ y → v ≤ chainGromov g m x y
  | 0, l, x, y, v, hlen, ⟨hhead, hlast, hc⟩, hxy => by
      rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩
      · simp at hhead
      · exact False.elim (hxy ((Option.some.inj hhead).symm.trans (Option.some.inj hlast)))
      · obtain rfl : x = a := (Option.some.inj hhead).symm
        obtain rfl : y = b := (Option.some.inj hlast).symm
        simpa [chainGromov] using List.isChain_pair.mp hc
      · simp at hlen
  | m + 1, l, x, y, v, hlen, ⟨hhead, hlast, hc⟩, hxy => by
      have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      by_cases hhalf : l.length ≤ 2 ^ m + 1
      · exact le_trans (isChainBound_le_chainGromov hn g hhalf ⟨hhead, hlast, hc⟩ hxy)
          (le_max_left _ _)
      · let k : ℕ := 2 ^ m
        have hk_lt : k < l.length := by omega
        let z : Fin n := l[k]
        have hcb1 : IsChainBound g x z v (l.take (k + 1)) :=
          ⟨by rw [List.head?_take]; simp [hhead],
            by rw [List.getLast?_take]; simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false,
              ↓reduceIte, Nat.add_sub_cancel, List.getElem?_eq_getElem hk_lt]; rfl,
            hc.take (k + 1)⟩
        have hcb2 : IsChainBound g z y v (l.drop k) :=
          ⟨by rw [List.head?_drop, List.getElem?_eq_getElem hk_lt],
            by rw [List.getLast?_drop]; simp [Nat.not_le_of_lt hk_lt, hlast],
            hc.drop k⟩
        have hlen1 : (l.take (k + 1)).length ≤ 2 ^ m + 1 := by
          simp only [List.length_take, k]
          exact min_le_left _ _
        have hlen2 : (l.drop k).length ≤ 2 ^ m + 1 := by
          simp only [List.length_drop, k]
          rw [pow_succ'] at hlen
          omega
        by_cases hxz : x = z
        · rw [← hxz] at hcb2
          exact le_trans (isChainBound_le_chainGromov hn g hlen2 hcb2 hxy) (le_max_left _ _)
        by_cases hzy : z = y
        · rw [hzy] at hcb1
          exact le_trans (isChainBound_le_chainGromov hn g hlen1 hcb1 hxy) (le_max_left _ _)
        simp only [chainGromov]
        exact le_max_of_le_right (le_trans (le_min
          (isChainBound_le_chainGromov hn g hlen1 hcb1 hxz)
          (isChainBound_le_chainGromov hn g hlen2 hcb2 hzy))
          (le_ciSup (f := fun w : Fin n ↦ min (chainGromov g m x w) (chainGromov g m w y))
            (Finite.bddAbove_range _) z))

private lemma exists_nodup_subchain {n : ℕ} {g : Fin n → Fin n → ℝ} {v : ℝ} :
    ∀ (l : List (Fin n)) (x y : Fin n), IsChainBound g x y v l →
      ∃ l₀ : List (Fin n), l₀.Nodup ∧ IsChainBound g x y v l₀
  | [], _, _, ⟨hhead, _⟩ => by simp at hhead
  | a :: t, x, y, ⟨hhead, hlast, hc⟩ => by
      obtain rfl : x = a := (Option.some.inj hhead).symm
      rcases t with _ | ⟨b, t'⟩
      · obtain rfl : x = y := Option.some.inj hlast
        exact ⟨[x], List.nodup_singleton x, rfl, rfl, List.isChain_singleton x⟩
      · obtain ⟨l₁, hnodup₁, hhead₁, hlast₁, hc₁⟩ := exists_nodup_subchain (b :: t') b y
          ⟨rfl, hlast, (List.isChain_cons.mp hc).2⟩
        have hne₁ : l₁ ≠ [] := by rintro rfl; simp at hhead₁
        by_cases hx_mem : x ∈ l₁
        · obtain ⟨p₁, p₂, rfl⟩ := List.append_of_mem hx_mem
          refine ⟨x :: p₂, (List.nodup_append.mp hnodup₁).2.1, rfl, ?_,
            (List.isChain_append.mp hc₁).2.1⟩
          rwa [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hlast₁
        · refine ⟨x :: l₁, List.nodup_cons.mpr ⟨hx_mem, hnodup₁⟩, rfl,
            by rw [List.getLast?_cons_of_ne_nil hne₁]; exact hlast₁, ?_⟩
          rcases l₁ with _ | ⟨w, l₁'⟩
          · exact False.elim (hne₁ rfl)
          obtain rfl : b = w := (Option.some.inj hhead₁).symm
          exact List.isChain_cons_cons.mpr ⟨(List.isChain_cons.mp hc).1 b List.head?_cons, hc₁⟩

/-- Explicit Gromov tree approximation on `Fin n`: for `0 < n` and `0 ≤ δ`, every `δ`-hyperbolic
pseudometric `d` admits a `0`-hyperbolic metric `d'` satisfying
`d i j - 2 * (Nat.clog 2 n : ℝ) * δ ≤ d' i j` and `d' i j ≤ d i j` for all `i, j`. -/
theorem gromov_tree_approximation_explicit {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 ≤ δ)
    {d : Fin n → Fin n → ℝ} (hd : IsDeltaHyperbolic δ d) :
    ∃ d' : Fin n → Fin n → ℝ, IsDeltaHyperbolic 0 d' ∧
      ∀ i j, d i j - 2 * (Nat.clog 2 n : ℝ) * δ ≤ d' i j ∧ d' i j ≤ d i j := by
  let r : Fin n := ⟨0, hn⟩
  let g := gromovProd d r
  let k : ℕ := Nat.clog 2 n
  let g' := chainGromov g k
  have hg'_symm := chainGromov_symm (gromovProd_symm hd r) k
  have hg'_ge := le_chainGromov_self g k
  have hg'_le_dr := chainGromov_le_bound hn (gromovProd_le_left hd r) k
  have hg'_self : ∀ x, g' x x = d r x := fun x ↦
    le_antisymm (hg'_le_dr x x) (by rw [← gromovProd_self hd r x]; exact hg'_ge x x)
  have hg'_le_add := chainGromov_le_add hn hδ (gromovProd_approx_ultrametric hd r) k
  have hg'_ultra : ∀ x y z, min (g' x z) (g' z y) ≤ g' x y := fun x y z ↦ by
    by_cases hxy : x = y
    · subst hxy
      rw [hg'_self x]
      exact le_trans (min_le_left _ _) (hg'_le_dr x z)
    · by_cases hxz : x = z
      · subst hxz
        exact min_le_right _ _
      by_cases hzy : z = y
      · subst hzy
        exact min_le_left _ _
      obtain ⟨l₁, _, hcb₁⟩ := exists_chainBound_of_chainGromov hn g k x z
      obtain ⟨l₂, _, hcb₂⟩ := exists_chainBound_of_chainGromov hn g k z y
      obtain ⟨l₀, hnodup, hcb₀⟩ := exists_nodup_subchain _ x y (hcb₁.append_tail hcb₂).2
      exact isChainBound_le_chainGromov hn g
        (le_trans (by simpa using hnodup.length_le_card)
          (le_trans (Nat.le_pow_clog (by norm_num) n) (Nat.le_succ _))) hcb₀ hxy
  let d' : Fin n → Fin n → ℝ := fun x y ↦ d r x + d r y - 2 * g' x y
  refine ⟨d', isDeltaHyperbolic_zero_mk
    (fun x ↦ by dsimp only [d']; rw [hg'_self x]; ring)
    (fun x y ↦ by dsimp only [d', g', g]; rw [hg'_symm x y]; ring)
    (fun i j k l ↦ ?_), fun i j ↦ ?_⟩
  · rcases min_le_iff.mp (ultrametric_four_point_sum hg'_symm hg'_ultra i j k l) with hl | hr
    · exact le_max_of_le_left (by dsimp only [d']; linarith)
    · exact le_max_of_le_right (by dsimp only [d']; linarith)
  · have hdist := dist_eq_of_gromovProd d r i j
    dsimp only [d', g]
    exact ⟨by linarith [hg'_le_add i j], by linarith [hg'_ge i j]⟩

/-- For every `0 < n` and `0 < δ`, there exists a constant `c` depending only on `n` and `δ`
such that every `δ`-hyperbolic pseudometric `d` on `Fin n` admits a `0`-hyperbolic metric `d'`
satisfying `d i j - c ≤ d' i j` and `d' i j ≤ d i j` for all `i, j`. -/
theorem gromov_tree_approximation {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ, ∀ d : Fin n → Fin n → ℝ, IsDeltaHyperbolic δ d →
      ∃ d' : Fin n → Fin n → ℝ, IsDeltaHyperbolic 0 d' ∧
        ∀ i j, d i j - c ≤ d' i j ∧ d' i j ≤ d i j :=
  ⟨2 * (Nat.clog 2 n : ℝ) * δ,
    fun _ hd ↦ gromov_tree_approximation_explicit hn (le_of_lt hδ) hd⟩

/-! ### Multiplicative Hausdorff Approximation on `\underline{Δ}_n^+(𝕋_p)` -/

private lemma log_le_log_add_mul_log_two {p x y : ℝ} (hp : 0 < p) (hx : 0 < x) (hy : 0 < y)
    (h : x ^ p⁻¹ ≤ 2 * y ^ p⁻¹) :
    Real.log x ≤ Real.log y + p * Real.log 2 := by
  have h1 := Real.log_le_log (Real.rpow_pos_of_pos hx p⁻¹) h
  rw [Real.log_rpow hx, Real.log_mul (by norm_num) (ne_of_gt (Real.rpow_pos_of_pos hy p⁻¹)),
    Real.log_rpow hy] at h1
  have hm := mul_le_mul_of_nonneg_left h1 (le_of_lt hp)
  have hp_ne : p ≠ 0 := ne_of_gt hp
  have hpx : p * (p⁻¹ * Real.log x) = Real.log x := by field_simp [hp_ne]
  have hpy : p * (Real.log 2 + p⁻¹ * Real.log y) = p * Real.log 2 + Real.log y := by
    field_simp [hp_ne]
  linarith

/-- For every `0 < n` and `0 < p`, there exists `c ≥ 0` such that every matrix
`M ∈ normPosTriangularSet n p` admits `M' ∈ normPosTriangularSet n 0` within two-sided
multiplicative factor `e^c` entrywise. -/
theorem finite_hausdorff_triangular_p_zero {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : 0 < p) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ M ∈ normPosTriangularSet n p, ∃ M' ∈ normPosTriangularSet n 0,
      ∀ i j, Real.exp (-c) * M i j ≤ M' i j ∧ M' i j ≤ Real.exp c * M i j := by
  let s : ℝ := p * Real.log 2
  have hs_pos : 0 < s := mul_pos hp (Real.log_pos (by norm_num))
  let δ : ℝ := (3 / 2 : ℝ) * s
  let c₀ : ℝ := 2 * (Nat.clog 2 n : ℝ) * δ
  let c : ℝ := c₀ + s
  refine ⟨c, by positivity, fun M hM ↦ ?_⟩
  rw [mem_normPosTriangularSet, mem_posTriangularSet_of_ne (ne_of_gt hp)] at hM
  obtain ⟨⟨⟨hSymm, _, hp_tri⟩, hPos⟩, hDiag⟩ := hM
  let q : Fin n → Fin n → ℝ := fun i j ↦ Real.log (M i j)
  have hq_diag : ∀ i, q i i = 0 := fun i ↦ by simp [q, hDiag i]
  have hq_symm : ∀ i j, q i j = q j i := fun i j ↦ congrArg Real.log (hSymm.apply j i)
  have hq_lo : ∀ i j, -s / 2 ≤ q i j := fun i j ↦ by
    have h_ii := hp_tri i i j j
    rw [hDiag i, hDiag j, one_mul, ← two_mul] at h_ii
    have hlog := log_le_log_add_mul_log_two hp zero_lt_one (mul_pos (hPos i j) (hPos i j)) h_ii
    rw [Real.log_one, Real.log_mul (ne_of_gt (hPos i j)) (ne_of_gt (hPos i j))] at hlog
    dsimp only [q, s] at hlog ⊢
    linarith
  have hq_four : ∀ i j k l, q i j + q k l ≤ max (q i k + q j l) (q i l + q j k) + s :=
    fun i j k l ↦ by
      have hijkl := hp_tri i j k l
      have hstep : ∀ u₁ v₁ u₂ v₂ : Fin n,
          (M i j * M k l) ^ p⁻¹ ≤ 2 * (M u₁ v₁ * M u₂ v₂) ^ p⁻¹ →
          q i j + q k l ≤ q u₁ v₁ + q u₂ v₂ + s := fun u₁ v₁ u₂ v₂ hle ↦ by
        have hlog := log_le_log_add_mul_log_two hp
          (mul_pos (hPos i j) (hPos k l)) (mul_pos (hPos u₁ v₁) (hPos u₂ v₂)) hle
        rw [Real.log_mul (ne_of_gt (hPos i j)) (ne_of_gt (hPos k l)),
          Real.log_mul (ne_of_gt (hPos u₁ v₁)) (ne_of_gt (hPos u₂ v₂))] at hlog
        exact hlog
      rcases le_total ((M i k * M j l) ^ p⁻¹) ((M i l * M j k) ^ p⁻¹) with hle | hge
      · have h1 := hstep i l j k (by linarith)
        linarith [le_max_right (q i k + q j l) (q i l + q j k)]
      · have h1 := hstep i k j l (by linarith)
        linarith [le_max_left (q i k + q j l) (q i l + q j k)]
  have hq_tri : ∀ i j k, q i k ≤ q i j + q j k + s := fun i j k ↦ by
    have h := hq_four i k j j
    rw [hq_diag j, add_zero, hq_symm k j, max_self] at h
    exact h
  let d : Fin n → Fin n → ℝ := fun i j ↦ if i = j then 0 else q i j + s
  have hd_bounds : ∀ a b : Fin n, q a b ≤ d a b ∧ d a b ≤ q a b + s := fun a b ↦ by
    by_cases hab : a = b
    · subst hab; simp [d, hq_diag a, le_of_lt hs_pos]
    · simp [d, hab, le_of_lt hs_pos]
  have hd_nonneg : ∀ i j, 0 ≤ d i j := fun i j ↦ by
    by_cases hij : i = j
    · simp [d, hij]
    · simp only [d, hij, ↓reduceIte]
      linarith [hq_lo i j]
  have hd_hyp : IsDeltaHyperbolic δ d := by
    rw [isDeltaHyperbolic_iff]
    refine ⟨fun i ↦ by simp [d], fun i j ↦ ?_, hd_nonneg, fun i j k ↦ ?_, fun i j k l ↦ ?_⟩
    · by_cases hij : i = j
      · subst hij; rfl
      · simp [d, hij, Ne.symm hij, hq_symm i j]
    · by_cases hik : i = k
      · subst hik; simp only [d, ↓reduceIte]; linarith [hd_nonneg i j, hd_nonneg j i]
      by_cases hij : i = j
      · subst hij; simp [d]
      by_cases hjk : j = k
      · subst hjk; simp [d]
      simp only [d, hik, hij, hjk, ↓reduceIte]
      linarith [hq_tri i j k]
    · rcases le_max_iff.mp (sub_le_iff_le_add.mpr (hq_four i j k l)) with hl | hr
      · exact le_max_of_le_left (by
          dsimp only [δ]
          linarith [(hd_bounds i j).2, (hd_bounds k l).2, (hd_bounds i k).1, (hd_bounds j l).1])
      · exact le_max_of_le_right (by
          dsimp only [δ]
          linarith [(hd_bounds i j).2, (hd_bounds k l).2, (hd_bounds i l).1, (hd_bounds j k).1])
  obtain ⟨d', hd', hdd'⟩ := gromov_tree_approximation_explicit hn (by positivity) hd_hyp
  refine ⟨Matrix.of fun i j ↦ Real.exp (d' i j),
    mem_normPosTriangularSet.mpr
      ⟨exp_mem_posTriangularZero_of_zeroHyperbolic hd', fun i ↦ by simp [hd'.diag i]⟩,
    fun i j ↦ ?_⟩
  have h1 := (hdd' i j).1
  have h2 := (hdd' i j).2
  have h3 := (hd_bounds i j).1
  have h4 := (hd_bounds i j).2
  dsimp only [c, c₀, q] at h1 h2 h3 h4 ⊢
  exact ⟨by rw [← Real.exp_log (hPos i j), ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith),
    by rw [← Real.exp_log (hPos i j), ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)⟩

/-- Specialization of `finite_hausdorff_triangular_p_zero` to `p = 2`: `\underline{Δ}_n^+(𝕋_2)`
and `\underline{Δ}_n^+(𝕋_0)` lie within finite two-sided multiplicative Hausdorff distance. -/
theorem finite_hausdorff_triangular_two_zero {n : ℕ} (hn : 0 < n) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ M ∈ normPosTriangularSet n 2, ∃ M' ∈ normPosTriangularSet n 0,
      ∀ i j, Real.exp (-c) * M i j ≤ M' i j ∧ M' i j ≤ Real.exp c * M i j :=
  finite_hausdorff_triangular_p_zero hn (by norm_num)

/-! ### Theorem B and Integral Polyhedrality of `BR(𝕃_n^+)` -/

/-- For every `n` and `0 ≤ p`, the cone `\underline{\mathrm{BR}}(Δ_n^+(𝕋_p))` of reduced bounded
ratios on `Δ_n^+(𝕋_p)` equals the dual cut cone `\mathrm{Cut}_n^\vee`. -/
theorem reducedBoundedRatios_posTriangular_eq_dualCutCone (n : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    reducedBoundedRatios (posTriangularSet n p) = dualCutCone n := by
  rcases eq_or_lt_of_le hp with rfl | hp_pos
  · exact reducedBoundedRatios_posTriangularZero_eq_dualCutCone n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hset_eq : posTriangularSet 0 p = posTriangularSet 0 0 := by
      ext M
      rw [mem_posTriangularSet_of_ne (ne_of_gt hp_pos), mem_posTriangularSet_zero]
      exact ⟨fun _ ↦ ⟨⟨by ext i; exact Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩,
          fun i ↦ Fin.elim0 i⟩,
        fun _ ↦ ⟨⟨by ext i; exact Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩,
          fun i ↦ Fin.elim0 i⟩⟩
    rw [hset_eq, reducedBoundedRatios_posTriangularZero_eq_dualCutCone 0]
  · rw [← reducedBoundedRatios_posTriangularZero_eq_dualCutCone n]
    symm
    refine reducedBoundedRatios_eq_of_two_sided_bound
      (posTriangularZero_subset_posTriangular n hp)
      (fun _ hM ↦ (mem_posTriangularSet_of_ne (ne_of_gt hp_pos) |>.mp hM).2) ?_
    obtain ⟨c, _, hc⟩ := finite_hausdorff_triangular_p_zero hn hp_pos
    refine ⟨c, fun M hM hDiag ↦ ?_⟩
    obtain ⟨M', hM', hMM'⟩ := hc M (mem_normPosTriangularSet.mpr ⟨hM, hDiag⟩)
    rw [mem_normPosTriangularSet] at hM'
    exact ⟨M', hM'.1, hM'.2, hMM'⟩

/-- The cone `\underline{\mathrm{BR}}(𝕃_n^+)` of reduced bounded ratios on `𝕃_n^+` coincides with
the dual cut cone `\mathrm{Cut}_n^\vee`. -/
theorem reducedBoundedRatios_posLorentzian_eq_dualCutCone (n : ℕ) :
    reducedBoundedRatios (posLorentzianSet n) = dualCutCone n := by
  apply Set.Subset.antisymm
  · rw [← reducedBoundedRatios_posTriangularZero_eq_dualCutCone n]
    exact reducedBoundedRatios_anti (posTriangularZero_subset_posLorentzian n)
  · rw [← reducedBoundedRatios_posTriangular_eq_dualCutCone n (p := 2) (by norm_num)]
    exact reducedBoundedRatios_anti (posLorentzian_subset_posTriangularTwo n)

private def IsIntVec {ι : Type*} (v : ι → ℝ) : Prop :=
  ∀ i : ι, ∃ z : ℤ, v i = z

private lemma IsIntVec.add {ι : Type*} {u v : ι → ℝ} (hu : IsIntVec u) (hv : IsIntVec v) :
    IsIntVec (u + v) := fun i ↦ by
  obtain ⟨z₁, hz₁⟩ := hu i
  obtain ⟨z₂, hz₂⟩ := hv i
  exact ⟨z₁ + z₂, by simp [hz₁, hz₂]⟩

private lemma IsIntVec.smul_int {ι : Type*} {c : ℝ} (hc : ∃ z : ℤ, c = z)
    {u : ι → ℝ} (hu : IsIntVec u) : IsIntVec (c • u) := fun i ↦ by
  obtain ⟨z, rfl⟩ := hc
  obtain ⟨z₁, hz₁⟩ := hu i
  exact ⟨z * z₁, by simp [Pi.smul_apply, smul_eq_mul, hz₁]⟩

private lemma sum_isInt {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, ∃ z : ℤ, f i = z) : ∃ z : ℤ, (∑ i ∈ s, f i) = z := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
    obtain ⟨za, hza⟩ := hf a (Finset.mem_insert_self a s)
    obtain ⟨zs, hzs⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact ⟨za + zs, by rw [Finset.sum_insert ha, hza, hzs, Int.cast_add]⟩

private def halfspacePointedCone {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (φ : E →ₗ[ℝ] ℝ) : PointedCone ℝ E where
  carrier := { x | φ x ≤ 0 }
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    change φ (x + y) ≤ 0
    rw [map_add]
    linarith [show φ x ≤ 0 from hx, show φ y ≤ 0 from hy]
  smul_mem' c {x} hx := by
    change φ ((c : ℝ) • x) ≤ 0
    rw [map_smul, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos c.2 hx

private lemma pointedCone_int_fg_inf_halfspace {ι : Type*}
    {C : PointedCone ℝ (ι → ℝ)} {G : Finset (ι → ℝ)}
    (hG_int : ∀ g ∈ G, IsIntVec g)
    (hG_span : PointedCone.hull ℝ (G : Set (ι → ℝ)) = C)
    (φ : (ι → ℝ) →ₗ[ℝ] ℝ) (hφ_int : ∀ g, IsIntVec g → ∃ z : ℤ, φ g = z) :
    ∃ G' : Finset (ι → ℝ), (∀ g ∈ G', IsIntVec g) ∧
      PointedCone.hull ℝ (G' : Set (ι → ℝ)) = C ⊓ halfspacePointedCone φ := by
  classical
  have hG_sub : ∀ g ∈ G, g ∈ C := fun g hg ↦ hG_span ▸ PointedCone.subset_hull hg
  let Gge := G.filter fun g ↦ 0 ≤ φ g
  let Glt := G.filter fun g ↦ φ g < 0
  let G' : Finset (ι → ℝ) := Gge.filter (fun g ↦ φ g = 0) ∪ Glt ∪
      (Gge ×ˢ Glt).image fun p ↦ (-φ p.2) • p.1 + (φ p.1) • p.2
  refine ⟨G', fun g' hg' ↦ ?_, le_antisymm ?_ ?_⟩
  · simp only [G', Gge, Glt, Finset.mem_union, Finset.mem_filter,
      Finset.mem_image, Finset.mem_product] at hg'
    rcases hg' with ((⟨⟨hg, _⟩, _⟩ | ⟨hg, _⟩) | ⟨⟨u, v⟩, ⟨⟨hu, _⟩, ⟨hv, _⟩⟩, rfl⟩)
    · exact hG_int _ hg
    · exact hG_int _ hg
    · obtain ⟨zv, hzv⟩ := hφ_int v (hG_int v hv)
      obtain ⟨zu, hzu⟩ := hφ_int u (hG_int u hu)
      exact (IsIntVec.smul_int ⟨-zv, by simp [hzv]⟩ (hG_int u hu)).add
        (IsIntVec.smul_int ⟨zu, hzu⟩ (hG_int v hv))
  · rw [Submodule.span_le]
    intro g' hg'
    simp only [G', Gge, Glt, Finset.mem_coe, Finset.mem_union, Finset.mem_filter,
      Finset.mem_image, Finset.mem_product] at hg'
    rcases hg' with ((⟨⟨hg, _⟩, h0⟩ | ⟨hg, hlt⟩) | ⟨⟨u, v⟩, ⟨⟨hu, huge⟩, ⟨hv, hvlt⟩⟩, rfl⟩)
    · exact ⟨hG_sub _ hg, by simp [halfspacePointedCone, h0]⟩
    · exact ⟨hG_sub _ hg, by simp [halfspacePointedCone, le_of_lt hlt]⟩
    · refine ⟨C.add_mem (C.smul_mem (neg_nonneg.mpr (le_of_lt hvlt)) (hG_sub _ hu))
        (C.smul_mem huge (hG_sub _ hv)), ?_⟩
      change φ ((-φ v) • u + (φ u) • v) ≤ 0
      simp only [map_add, map_smul, smul_eq_mul]
      linarith [show (-φ v) * φ u + φ u * φ v = 0 by ring]
  · intro x ⟨hxC, hxφ⟩
    rw [SetLike.mem_coe, ← hG_span] at hxC
    change x ∈ Submodule.span (Nonneg ℝ) (G : Set (ι → ℝ)) at hxC
    rw [Submodule.mem_span_finset] at hxC
    rcases hxC with ⟨c, _, rfl⟩
    have hsplit : (∑ g ∈ G, c g • g) = (∑ u ∈ Gge, c u • u) + ∑ v ∈ Glt, c v • v := by
      simpa only [Gge, Glt, not_le] using
        (Finset.sum_filter_add_sum_filter_not G (fun g ↦ 0 ≤ φ g) (fun g ↦ c g • g)).symm
    let xge : ι → ℝ := ∑ u ∈ Gge, c u • u
    let xlt : ι → ℝ := ∑ v ∈ Glt, c v • v
    have hsmul : ∀ (r : Nonneg ℝ) (y : ι → ℝ), r • y = (r : ℝ) • y := fun _ _ ↦ rfl
    have hxlt_mem : ∀ r : ℝ, 0 ≤ r → r • xlt ∈ PointedCone.hull ℝ (G' : Set (ι → ℝ)) :=
      fun r hr ↦ by
        rw [Finset.smul_sum]
        refine Submodule.sum_mem _ fun v hv ↦ ?_
        rw [show r • c v • v = (r * (c v : ℝ)) • v from smul_smul r (c v : ℝ) v]
        exact Submodule.smul_mem _ (⟨r * (c v : ℝ), mul_nonneg hr (c v).2⟩ : Nonneg ℝ)
          (PointedCone.subset_hull (by simp [G', hv]))
    have hφ_ge : 0 ≤ φ xge := by
      simp only [xge, map_sum, hsmul, map_smul, smul_eq_mul]
      exact Finset.sum_nonneg fun u hu ↦ mul_nonneg (c u).2 (Finset.mem_filter.mp hu).2
    have hφ_le : φ xge ≤ -φ xlt := by
      have h1 : φ (∑ g ∈ G, c g • g) ≤ 0 := hxφ
      rw [hsplit, map_add] at h1
      change φ xge + φ xlt ≤ 0 at h1
      linarith
    rw [hsplit]
    change xge + xlt ∈ PointedCone.hull ℝ (G' : Set (ι → ℝ))
    rcases eq_or_lt_of_le hφ_ge with h0 | hpos
    · have hxge_mem : xge ∈ PointedCone.hull ℝ (G' : Set (ι → ℝ)) :=
        Submodule.sum_mem _ fun u hu ↦ by
          simp only [xge, map_sum, hsmul, map_smul, smul_eq_mul] at h0
          have hu0 := (Finset.sum_eq_zero_iff_of_nonneg fun w hw ↦
            mul_nonneg (c w).2 (Finset.mem_filter.mp hw).2).mp h0.symm u hu
          rcases mul_eq_zero.mp hu0 with hcu | hφu
          · rw [show c u = 0 from Subtype.ext hcu, zero_smul]
            exact Submodule.zero_mem _
          · exact Submodule.smul_mem _ (c u) (PointedCone.subset_hull (by simp [G', hu, hφu]))
      exact Submodule.add_mem _ hxge_mem (by simpa using hxlt_mem 1 zero_le_one)
    · let D : ℝ := -φ xlt
      have hD_pos : 0 < D := by dsimp [D]; linarith
      have hmix_id : D • xge + (φ xge) • xlt =
          ∑ u ∈ Gge, ∑ v ∈ Glt, ((c u : ℝ) * (c v : ℝ)) • ((-φ v) • u + (φ u) • v) := by
        simp only [D, xge, xlt, map_sum, hsmul, map_smul, smul_eq_mul, neg_smul,
          Finset.smul_sum, Finset.sum_smul, smul_add, ← Finset.sum_neg_distrib]
        rw [Finset.sum_comm (s := Glt) (t := Gge)]
        simp only [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
        module
      have hmix_mem : xge + (φ xge / D) • xlt ∈ PointedCone.hull ℝ (G' : Set (ι → ℝ)) := by
        rw [show xge + (φ xge / D) • xlt = D⁻¹ • (D • xge + (φ xge) • xlt) by
          rw [smul_add, smul_smul, inv_mul_cancel₀ (ne_of_gt hD_pos), one_smul, smul_smul,
            div_eq_inv_mul], hmix_id]
        refine Submodule.smul_mem _ (⟨D⁻¹, inv_nonneg.mpr (le_of_lt hD_pos)⟩ : Nonneg ℝ)
          (Submodule.sum_mem _ fun u hu ↦ Submodule.sum_mem _ fun v hv ↦
            Submodule.smul_mem _ (⟨(c u : ℝ) * (c v : ℝ), mul_nonneg (c u).2 (c v).2⟩ : Nonneg ℝ)
              (PointedCone.subset_hull (Finset.mem_coe.mpr (Finset.mem_union_right _
                (Finset.mem_image.mpr ⟨(u, v), Finset.mem_product.mpr ⟨hu, hv⟩, rfl⟩)))))
      rw [show xge + xlt = (xge + (φ xge / D) • xlt) + (1 - φ xge / D) • xlt by
        rw [sub_smul, one_smul]; abel]
      exact Submodule.add_mem _ hmix_mem
        (hxlt_mem _ (by rw [sub_nonneg, div_le_one hD_pos]; exact hφ_le))

private lemma pointedCone_top_int_fg {ι : Type*} [Finite ι] :
    ∃ G : Finset (ι → ℝ), (∀ g ∈ G, IsIntVec g) ∧
      PointedCone.hull ℝ (G : Set (ι → ℝ)) = (⊤ : PointedCone ℝ (ι → ℝ)) := by
  classical
  cases nonempty_fintype ι
  let G : Finset (ι → ℝ) := Finset.univ.image (fun e : ι ↦ (Pi.single e (1 : ℝ) : ι → ℝ)) ∪
      Finset.univ.image (fun e : ι ↦ (Pi.single e (-1 : ℝ) : ι → ℝ))
  refine ⟨G, fun g hg ↦ ?_, le_antisymm le_top fun x _ ↦ ?_⟩
  · simp only [G, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hg
    rcases hg with (⟨e, rfl⟩ | ⟨e, rfl⟩) <;> intro i <;>
      by_cases hi : i = e
    · subst hi; exact ⟨1, by simp⟩
    · exact ⟨0, by simp [hi]⟩
    · subst hi; exact ⟨-1, by simp⟩
    · exact ⟨0, by simp [hi]⟩
  · rw [show x = ∑ e : ι, (Pi.single e (x e) : ι → ℝ) by ext i; simp [Pi.single_apply]]
    refine Submodule.sum_mem _ fun e _ ↦ ?_
    let s : ℝ := if 0 ≤ x e then 1 else -1
    have hs_nonneg : 0 ≤ s * x e := by dsimp only [s]; split_ifs with h <;> linarith
    have hsingle : (Pi.single e (x e) : ι → ℝ) =
        (⟨s * x e, hs_nonneg⟩ : Nonneg ℝ) • Pi.single e s :=
      funext fun i ↦ by
        by_cases hi : i = e
        · subst hi
          simp only [Pi.single_eq_same, Pi.smul_apply, Nonneg.mk_smul, smul_eq_mul, s]
          split_ifs <;> ring
        · simp [hi]
    rw [hsingle]
    exact Submodule.smul_mem _ _
      (PointedCone.subset_hull (by dsimp only [s, G]; split_ifs <;> simp))

private lemma two_smul_liftReducedRatio_isIntegral {n : ℕ} {β : StrictUpperIndex n → ℝ}
    (hβ : IsIntVec β) : IsIntegralRatio ((2 : ℝ) • liftReducedRatio β) := by
  rw [isIntegralRatio_iff]
  intro ⟨⟨i, j⟩, hij⟩
  simp only [Pi.smul_apply, smul_eq_mul]
  by_cases h : i = j
  · subst h
    have heq : (⟨(i, i), hij⟩ : UpperIndex n) = UpperIndex.ofPair i i :=
      (UpperIndex.ofPair_self i).symm
    rw [heq, two_mul_liftReducedRatio_self β i]
    obtain ⟨zs, hzs⟩ := sum_isInt (Finset.univ.erase i)
      (f := fun k ↦ liftReducedRatio β (UpperIndex.ofPair i k)) fun k hk ↦ by
        have hik : i ≠ k := (Finset.ne_of_mem_erase hk).symm
        rw [liftReducedRatio_ofPair_of_ne β hik]
        exact hβ _
    exact ⟨-zs, by rw [hzs, Int.cast_neg]⟩
  · have hlt : i < j := lt_of_le_of_ne hij h
    have heq : (⟨(i, j), hij⟩ : UpperIndex n) = ⟨(i, j), le_of_lt hlt⟩ := rfl
    rw [heq, liftReducedRatio_of_lt β hlt]
    obtain ⟨z, hz⟩ := hβ ⟨(i, j), hlt⟩
    exact ⟨2 * z, by rw [hz]; push_cast; ring⟩

/-- The cone `\mathrm{BR}(𝕃_n^+)` of bounded ratios on positive Lorentzian matrices is a finitely
generated integral polyhedral cone: there exists a finite set `s` of integral exponent vectors
generating `\mathrm{BR}(𝕃_n^+)` over `ℝ_{≥ 0}`. -/
theorem boundedRatios_posLorentzian_integral_fg (n : ℕ) :
    ∃ s : Finset (UpperIndex n → ℝ),
      (∀ g ∈ s, IsIntegralRatio g) ∧
        PointedCone.hull ℝ (s : Set (UpperIndex n → ℝ)) =
          boundedRatiosCone (posLorentzianSet n) (posLorentzianSet_pos n) := by
  classical
  let hpos := posLorentzianSet_pos n
  let cutLin : Finset (Fin n) → (StrictUpperIndex n → ℝ) →ₗ[ℝ] ℝ := fun S ↦
    { toFun := fun α ↦ ∑ e : StrictUpperIndex n, α e * cutVec S e
      map_add' := fun α β ↦ by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c α ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun e _ ↦ by ring }
  have hcutLin_int : ∀ (S : Finset (Fin n)) (g : StrictUpperIndex n → ℝ),
      IsIntVec g → ∃ z : ℤ, cutLin S g = z := fun S g hg ↦
    sum_isInt Finset.univ fun e _ ↦ by
      obtain ⟨zg, hzg⟩ := hg e
      rw [hzg, cutVec_apply]
      split_ifs
      · exact ⟨zg, by simp⟩
      · exact ⟨0, by simp⟩
  let L_all : List (Finset (Fin n)) := (Finset.univ : Finset (Finset (Fin n))).toList
  have hred_eq : reducedBoundedRatiosCone (posLorentzianSet n) hpos =
      L_all.foldr (fun S C ↦ C ⊓ halfspacePointedCone (cutLin S)) ⊤ := by
    ext α
    change α ∈ reducedBoundedRatios (posLorentzianSet n) ↔ _
    rw [reducedBoundedRatios_posLorentzian_eq_dualCutCone n, mem_dualCutCone_iff]
    have hmem_fold : ∀ (L : List (Finset (Fin n))) (x : StrictUpperIndex n → ℝ),
        x ∈ L.foldr (fun S C ↦ C ⊓ halfspacePointedCone (cutLin S))
          (⊤ : PointedCone ℝ (StrictUpperIndex n → ℝ)) ↔
        ∀ S ∈ L, ∑ e : StrictUpperIndex n, x e * cutVec S e ≤ 0 := fun L x ↦ by
      induction L with
      | nil => simp
      | cons S L ih =>
        simp only [List.foldr_cons, Submodule.mem_inf, ih, List.mem_cons, forall_eq_or_imp]
        rw [and_comm]
        rfl
    rw [hmem_fold L_all α]
    exact ⟨fun h S _ ↦ h S, fun h S ↦ h S (Finset.mem_toList.mpr (mem_univ S))⟩
  have hred_int_fg : ∃ G₀ : Finset (StrictUpperIndex n → ℝ),
      (∀ g ∈ G₀, IsIntVec g) ∧
        PointedCone.hull ℝ (G₀ : Set (StrictUpperIndex n → ℝ)) =
          reducedBoundedRatiosCone (posLorentzianSet n) hpos := by
    rw [hred_eq]
    induction L_all with
    | nil => exact pointedCone_top_int_fg
    | cons S L ih =>
      obtain ⟨G, hG_int, hG_span⟩ := ih
      exact pointedCone_int_fg_inf_halfspace hG_int hG_span (cutLin S) (hcutLin_int S)
  obtain ⟨G₀, hG₀_int, hG₀_span⟩ := hred_int_fg
  have hJ_mem : (Matrix.of fun _ _ ↦ (1 : ℝ)) ∈ posTriangularSet n 0 := by
    rw [mem_posTriangularSet_zero]
    exact ⟨⟨by ext i j; rfl, fun _ _ ↦ zero_le_one, fun _ _ _ _ ↦ by simp⟩, fun _ _ ↦ zero_lt_one⟩
  have hX_ne : (posLorentzianSet n).Nonempty := ⟨_, posTriangularZero_subset_posLorentzian n hJ_mem⟩
  have hX_scale : ∀ c : Fin n → ℝ, (∀ i, 0 < c i) →
      ∀ p ∈ posLorentzianSet n, scaleMatrix c p ∈ posLorentzianSet n := fun c hc p hp ↦ by
    have heq : scaleMatrix c p = Matrix.diagonal c * p * Matrix.diagonal c := by
      ext i j
      simp only [scaleMatrix_apply, diagonal_mul, mul_diagonal]
      ring
    exact ⟨by rw [heq]; exact hp.1.diagScaling fun i ↦ le_of_lt (hc i), scaleMatrix_pos hc hp.2⟩
  let s : Finset (UpperIndex n → ℝ) := G₀.image fun β ↦ (2 : ℝ) • liftReducedRatio β
  refine ⟨s, fun g hg ↦ ?_, le_antisymm ?_ ?_⟩
  · obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp hg
    exact two_smul_liftReducedRatio_isIntegral (hG₀_int β hβ)
  · rw [Submodule.span_le]
    intro g hg
    obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp hg
    have hβ_red : β ∈ reducedBoundedRatios (posLorentzianSet n) := by
      change β ∈ reducedBoundedRatiosCone (posLorentzianSet n) hpos
      rw [← hG₀_span]
      exact PointedCone.subset_hull hβ
    have hlift_mem : liftReducedRatio β ∈ boundedRatiosCone (posLorentzianSet n) hpos :=
      (liftReducedRatio_mem_boundedRatios_iff hpos hX_scale β).mpr hβ_red
    exact (boundedRatiosCone (posLorentzianSet n) hpos).smul_mem (by norm_num : (0 : ℝ) ≤ 2)
      hlift_mem
  · intro α hα
    have hα_br : α ∈ boundedRatios (posLorentzianSet n) := hα
    have hbal := balancing_of_mem_boundedRatios hX_ne hpos hX_scale hα_br
    have hoff_mem : offDiagProj α ∈ reducedBoundedRatiosCone (posLorentzianSet n) hpos :=
      (liftReducedRatio_mem_boundedRatios_iff hpos hX_scale _).mp (by
        rw [liftReducedRatio_offDiagProj hbal]
        exact hα_br)
    rw [← hG₀_span] at hoff_mem
    change offDiagProj α ∈ Submodule.span (Nonneg ℝ) (G₀ : Set (StrictUpperIndex n → ℝ)) at hoff_mem
    rw [Submodule.mem_span_finset] at hoff_mem
    obtain ⟨c, _, hc_eq⟩ := hoff_mem
    have hα_eq : α = ∑ u ∈ G₀, ((c u : ℝ) / 2) • ((2 : ℝ) • liftReducedRatio u) := by
      calc α = liftReducedRatioLinearMap n (offDiagProj α) :=
            (liftReducedRatio_offDiagProj hbal).symm
        _ = liftReducedRatioLinearMap n (∑ u ∈ G₀, (c u : ℝ) • u) := by rw [← hc_eq]; rfl
        _ = ∑ u ∈ G₀, ((c u : ℝ) / 2) • ((2 : ℝ) • liftReducedRatio u) := by
            rw [map_sum]
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [map_smul, liftReducedRatioLinearMap_apply, smul_smul]
            congr 1
            ring
    rw [hα_eq]
    refine Submodule.sum_mem _ fun u hu ↦ ?_
    exact Submodule.smul_mem _ (⟨(c u : ℝ) / 2, div_nonneg (c u).2 (by norm_num)⟩ : Nonneg ℝ)
      (PointedCone.subset_hull (Finset.mem_image.mpr ⟨u, hu, rfl⟩))

/-- The cone `\mathrm{BR}(𝕃_n^+)` of bounded ratios on positive Lorentzian matrices is finitely
generated (`PointedCone.FG`). -/
theorem boundedRatios_posLorentzian_fg (n : ℕ) :
    (boundedRatiosCone (posLorentzianSet n) (posLorentzianSet_pos n)).FG := by
  obtain ⟨s, _, hs⟩ := boundedRatios_posLorentzian_integral_fg n
  exact ⟨s, hs⟩

/-! ### Hypermetric Bounded Ratios and Real Counterexample -/

private lemma sum_mul_cutVec_eq {n : ℕ} (h : Fin n → ℝ) (S : Finset (Fin n)) :
    (∑ e : StrictUpperIndex n, (h e.1.1 * h e.1.2) * cutVec S e) =
      (∑ i ∈ S, h i) * (∑ j ∈ Finset.univ \ S, h j) := by
  classical
  have h1 : (∑ i ∈ S, h i) * (∑ j ∈ Finset.univ \ S, h j) =
      ∑ i : Fin n, ∑ j : Fin n, if i ∈ S ∧ j ∉ S then h i * h j else 0 := by
    rw [Finset.sum_mul_sum, ← Finset.sum_product',
      show (S ×ˢ (Finset.univ \ S) : Finset (Fin n × Fin n)) =
        Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 ∈ S ∧ p.2 ∉ S by ext p; simp,
      Finset.sum_filter, Fintype.sum_prod_type]
  rw [h1]
  simp_rw [show ∀ i j : Fin n, (if i ∈ S ∧ j ∉ S then h i * h j else 0) =
      (if i < j ∧ i ∈ S ∧ j ∉ S then h i * h j else 0) +
      (if j < i ∧ i ∈ S ∧ j ∉ S then h i * h j else 0) from fun i j ↦ by
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [hij, not_lt_of_gt hij]
    · simp
    · simp [hji, not_lt_of_gt hji],
    Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j ↦ if j < i ∧ i ∈ S ∧ j ∉ S then h i * h j else 0),
    ← Finset.sum_add_distrib]
  simp_rw [← Finset.sum_add_distrib, show ∀ i j : Fin n,
      (if i < j ∧ i ∈ S ∧ j ∉ S then h i * h j else 0) +
      (if i < j ∧ j ∈ S ∧ i ∉ S then h j * h i else 0) =
      if i < j then (h i * h j) * (if (i ∈ S) ≠ (j ∈ S) then 1 else 0) else 0 from fun i j ↦ by
    by_cases hij : i < j <;> by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;>
      simp [hij, hi, hj, mul_comm]]
  rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
  exact (Finset.sum_subtype (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2)
    (fun p ↦ by simp)
    (fun p ↦ (h p.1 * h p.2) * (if (p.1 ∈ S) ≠ (p.2 ∈ S) then 1 else 0))).symm

/-- For every integer vector `h : Fin n → ℤ` with `∑ i, h i = 1`, the vector `(h_i h_j)_{i < j}`
lies in the dual cut cone `\mathrm{Cut}_n^\vee`. -/
theorem hypermetric_int_mem_dualCutCone {n : ℕ} (h : Fin n → ℤ) (hsum : ∑ i : Fin n, h i = 1) :
    (fun e : StrictUpperIndex n ↦ (h e.1.1 : ℝ) * (h e.1.2 : ℝ)) ∈ dualCutCone n := by
  rw [mem_dualCutCone_iff]
  intro S
  rw [sum_mul_cutVec_eq (fun i ↦ (h i : ℝ)) S]
  let s : ℤ := ∑ i ∈ S, h i
  have hcompl : (∑ j ∈ Finset.univ \ S, (h j : ℝ)) = ((1 - s : ℤ) : ℝ) := by
    have hpart := Finset.sum_sdiff (Finset.subset_univ S) (f := h)
    exact_mod_cast (show ∑ j ∈ Finset.univ \ S, h j = 1 - s by dsimp [s]; linarith)
  rw [show (∑ i ∈ S, (h i : ℝ)) = (s : ℝ) by exact_mod_cast rfl, hcompl]
  exact_mod_cast (show s * (1 - s) ≤ 0 by
    rcases le_or_gt s 0 with hle | hgt
    · exact mul_nonpos_of_nonpos_of_nonneg hle (by omega)
    · exact mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega))

/-- For every integer vector `h : Fin n → ℤ` with `∑ i, h i = 1`, the vector `(h_i h_j)_{i < j}`
is a reduced bounded ratio on `𝕃_n^+`. -/
theorem hypermetric_int_mem_reducedBoundedRatios {n : ℕ} (h : Fin n → ℤ)
    (hsum : ∑ i : Fin n, h i = 1) :
    (fun e : StrictUpperIndex n ↦ (h e.1.1 : ℝ) * (h e.1.2 : ℝ)) ∈
      reducedBoundedRatios (posLorentzianSet n) := by
  rw [reducedBoundedRatios_posLorentzian_eq_dualCutCone n]
  exact hypermetric_int_mem_dualCutCone h hsum

/-- Integrality of `h` cannot be omitted in the hypermetric criterion: for `n = 3` and
`h = (1/2, 1/2, 0)`, `∑ i, h i = 1`, yet `(h_i h_j)_{i < j}` lies outside `\mathrm{Cut}_3^\vee` and
`\underline{\mathrm{BR}}(𝕃_3^+)`. -/
theorem hypermetric_real_counterexample :
    let h : Fin 3 → ℝ := ![1 / 2, 1 / 2, 0]
    (∑ i : Fin 3, h i = 1) ∧
      (fun e : StrictUpperIndex 3 ↦ h e.1.1 * h e.1.2) ∉ dualCutCone 3 ∧
      (fun e : StrictUpperIndex 3 ↦ h e.1.1 * h e.1.2) ∉
        reducedBoundedRatios (posLorentzianSet 3) := by
  intro h
  have hsum : ∑ i : Fin 3, h i = 1 := by
    simp only [h, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
    norm_num
  have hnot_dual : (fun e : StrictUpperIndex 3 ↦ h e.1.1 * h e.1.2) ∉ dualCutCone 3 := by
    rw [mem_dualCutCone_iff]
    push Not
    refine ⟨({0} : Finset (Fin 3)), ?_⟩
    rw [sum_mul_cutVec_eq h ({0} : Finset (Fin 3)),
      show (Finset.univ \ ({0} : Finset (Fin 3))) = ({1, 2} : Finset (Fin 3)) by decide]
    simp [h]
  refine ⟨hsum, hnot_dual, ?_⟩
  rw [reducedBoundedRatios_posLorentzian_eq_dualCutCone 3]
  exact hnot_dual

end Papers.arxiv_2510_25030
