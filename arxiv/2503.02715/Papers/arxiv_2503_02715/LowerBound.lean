module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mats Bierwirth, Julia Hütte, Patrick
   Schnider, Bettina Speckmann, "Bounds for k-centers of point sets under
   $L_{\infty}$-bottleneck distance", arXiv:2503.02715, https://arxiv.org/abs/2503.02715.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Algebra.Order.Floor.Semiring
public import Papers.arxiv_2503_02715.Defs

import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential Lower Bound for the Restaurant Supply Problem

Formalizes Section 3 of Mats Bierwirth, Julia Hütte, Patrick Schnider, and Bettina Speckmann,
"Bounds for $k$-centers of point sets under $L_{\infty}$-bottleneck distance" (`arXiv:2503.02715`):

- **Six-point city construction** (`main.tex:121-128`): `unitCityPoint`, `cityPoint`, exact $C_6$
  intersection graph characterization (`cityPoint_dist_le_iff`), pairwise satisfiability of any two
  antipodal pairs, and non-satisfiability of all three antipodal pairs.
- **Probabilistic / finite-counting triple separation** (`main.tex:134-139`):
  `exists_triple_separating_coloring`.
- **Theorem 3.1** (`\label{thm:lower_bound}`, `main.tex:117-140`): `exists_lower_bound_placement`,
  holding for all `n m : ℕ`, `0 < δ`, and `0 < ε`.
-/

public section

namespace Papers.arxiv_2503_02715

section CityConstruction

/-- Unscaled six-point city in `(ℝ × ℝ, L_∞)` (`main.tex:121-128`): the `1`-balls around these six
points intersect if and only if the points are neighbors (or equal) on the `6`-cycle. -/
def unitCityPoint : Fin 6 → ℝ × ℝ
  | ⟨0, _⟩ => (0, 2)
  | ⟨1, _⟩ => (2, 1)
  | ⟨2, _⟩ => (2, -1)
  | ⟨3, _⟩ => (0, -2)
  | ⟨4, _⟩ => (-2, -1)
  | ⟨5, _⟩ => (-2, 1)

/-- Scaled six-point city centered at `origin` with radius scale `δ`. -/
def cityPoint (δ : ℝ) (origin : ℝ × ℝ) (i : Fin 6) : ℝ × ℝ :=
  (origin.1 + δ * (unitCityPoint i).1, origin.2 + δ * (unitCityPoint i).2)

private lemma dist_cityPoint_le_iff {δ : ℝ} (hδ : 0 < δ) (origin : ℝ × ℝ) (a b : Fin 6) :
    dist (cityPoint δ origin a) (cityPoint δ origin b) ≤ 2 * δ ↔
      |(unitCityPoint a).1 - (unitCityPoint b).1| ≤ 2 ∧
      |(unitCityPoint a).2 - (unitCityPoint b).2| ≤ 2 := by
  rw [dist_plane_le_iff]
  have h1 : (cityPoint δ origin a).1 - (cityPoint δ origin b).1 =
      δ * ((unitCityPoint a).1 - (unitCityPoint b).1) := by
    simp only [cityPoint]; ring
  have h2 : (cityPoint δ origin a).2 - (cityPoint δ origin b).2 =
      δ * ((unitCityPoint a).2 - (unitCityPoint b).2) := by
    simp only [cityPoint]; ring
  rw [h1, h2, abs_mul, abs_mul, abs_of_pos hδ]
  constructor
  · rintro ⟨hx, hy⟩
    exact ⟨by nlinarith, by nlinarith⟩
  · rintro ⟨hx, hy⟩
    exact ⟨by nlinarith, by nlinarith⟩

/-- Exact $C_6$ intersection characterization of `cityPoint`: two `δ`-balls intersect if and only if
the two vertices are equal or adjacent on the `6`-cycle. -/
theorem cityPoint_dist_le_iff {δ : ℝ} (hδ : 0 < δ) (origin : ℝ × ℝ) (a b : Fin 6) :
    dist (cityPoint δ origin a) (cityPoint δ origin b) ≤ 2 * δ ↔
      a = b ∨ (a.1 + 1) % 6 = b.1 ∨ (b.1 + 1) % 6 = a.1 := by
  rw [dist_cityPoint_le_iff hδ]
  fin_cases a <;> fin_cases b <;> simp only [unitCityPoint, Fin.mk.injEq] <;> norm_num

/-- Antipodal store placement in a city for choice `c : Fin 3` and store index `b : Fin 2`. -/
def cityAntipodal (δ : ℝ) (origin : ℝ × ℝ) (c : Fin 3) (b : Fin 2) : ℝ × ℝ :=
  cityPoint δ origin ⟨c.1 + 3 * b.1, by omega⟩

/-- Any two antipodal pair choices `c₁, c₂ : Fin 3` in the same city can be `δ`-satisfied by a
single `2`-store supermarket chain. -/
lemma cityAntipodal_pair_satisfiable {δ : ℝ} (hδ : 0 < δ) (origin : ℝ × ℝ) (c₁ c₂ : Fin 3) :
    ∃ s : Fin 2 → ℝ × ℝ,
      SatisfiesChain δ (cityAntipodal δ origin c₁) s ∧
      SatisfiesChain δ (cityAntipodal δ origin c₂) s := by
  have hmid : ∀ (a b : Fin 6), (a = b ∨ (a.1 + 1) % 6 = b.1 ∨ (b.1 + 1) % 6 = a.1) →
      ∃ p : ℝ × ℝ, dist p (cityPoint δ origin a) ≤ δ ∧ dist p (cityPoint δ origin b) ≤ δ := by
    intro a b hab
    have hd : dist (cityPoint δ origin a) (cityPoint δ origin b) ≤ 2 * δ :=
      (cityPoint_dist_le_iff hδ origin a b).mpr hab
    obtain ⟨p, hp₁, hp₂⟩ := (closedBall_plane_inter_nonempty_iff).mpr hd
    exact ⟨p, Metric.mem_closedBall.mp hp₁, Metric.mem_closedBall.mp hp₂⟩
  fin_cases c₁ <;> fin_cases c₂
  · exact ⟨cityAntipodal δ origin 0,
      ⟨Equiv.refl _, fun j ↦ by simp [hδ.le]⟩,
      ⟨Equiv.refl _, fun j ↦ by simp [hδ.le]⟩⟩
  · obtain ⟨p₀, hp₀₁, hp₀₂⟩ := hmid 0 1 (by decide)
    obtain ⟨p₁, hp₁₁, hp₁₂⟩ := hmid 3 4 (by decide)
    refine ⟨fun q ↦ if q = 0 then p₀ else p₁,
      ⟨Equiv.refl _, fun j ↦ by fin_cases j <;> simpa [cityAntipodal]⟩,
      ⟨Equiv.refl _, fun j ↦ by fin_cases j <;> simpa [cityAntipodal]⟩⟩
  · obtain ⟨p₀, hp₀₁, hp₀₂⟩ := hmid 0 5 (by decide)
    obtain ⟨p₁, hp₁₁, hp₁₂⟩ := hmid 3 2 (by decide)
    refine ⟨fun q ↦ if q = 0 then p₀ else p₁,
      ⟨Equiv.refl _, fun j ↦ by fin_cases j <;> simpa [cityAntipodal]⟩,
      ⟨Equiv.swap 0 1, fun j ↦ by
        fin_cases j
        · simpa [cityAntipodal, Equiv.swap_apply_left] using hp₀₂
        · simpa [cityAntipodal, Equiv.swap_apply_right] using hp₁₂⟩⟩
  · obtain ⟨p₀, hp₀₁, hp₀₂⟩ := hmid 1 0 (by decide)
    obtain ⟨p₁, hp₁₁, hp₁₂⟩ := hmid 4 3 (by decide)
    refine ⟨fun q ↦ if q = 0 then p₀ else p₁,
      ⟨Equiv.refl _, fun j ↦ by fin_cases j <;> simpa [cityAntipodal]⟩,
      ⟨Equiv.refl _, fun j ↦ by fin_cases j <;> simpa [cityAntipodal]⟩⟩
  · exact ⟨cityAntipodal δ origin 1,
      ⟨Equiv.refl _, fun j ↦ by simp [hδ.le]⟩,
      ⟨Equiv.refl _, fun j ↦ by simp [hδ.le]⟩⟩
  · obtain ⟨p₀, hp₀₁, hp₀₂⟩ := hmid 1 2 (by decide)
    obtain ⟨p₁, hp₁₁, hp₁₂⟩ := hmid 4 5 (by decide)
    refine ⟨fun q ↦ if q = 0 then p₀ else p₁,
      ⟨Equiv.refl _, fun j ↦ by fin_cases j <;> simpa [cityAntipodal]⟩,
      ⟨Equiv.refl _, fun j ↦ by fin_cases j <;> simpa [cityAntipodal]⟩⟩
  · obtain ⟨p₀, hp₀₁, hp₀₂⟩ := hmid 5 0 (by decide)
    obtain ⟨p₁, hp₁₁, hp₁₂⟩ := hmid 2 3 (by decide)
    refine ⟨fun q ↦ if q = 0 then p₀ else p₁,
      ⟨Equiv.swap 0 1, fun j ↦ by
        fin_cases j
        · simpa [cityAntipodal, Equiv.swap_apply_left] using hp₀₁
        · simpa [cityAntipodal, Equiv.swap_apply_right] using hp₁₁⟩,
      ⟨Equiv.refl _, fun j ↦ by fin_cases j <;> simpa [cityAntipodal]⟩⟩
  · obtain ⟨p₀, hp₀₁, hp₀₂⟩ := hmid 2 1 (by decide)
    obtain ⟨p₁, hp₁₁, hp₁₂⟩ := hmid 5 4 (by decide)
    refine ⟨fun q ↦ if q = 0 then p₀ else p₁,
      ⟨Equiv.refl _, fun j ↦ by fin_cases j <;> simpa [cityAntipodal]⟩,
      ⟨Equiv.refl _, fun j ↦ by fin_cases j <;> simpa [cityAntipodal]⟩⟩
  · exact ⟨cityAntipodal δ origin 2,
      ⟨Equiv.refl _, fun j ↦ by simp [hδ.le]⟩,
      ⟨Equiv.refl _, fun j ↦ by simp [hδ.le]⟩⟩

/-- No three pairwise distinct vertices of the `6`-cycle city are pairwise within distance `2 * δ`
(`C_6` is triangle-free). -/
lemma cityPoint_no_triangle {δ : ℝ} (hδ : 0 < δ) (origin : ℝ × ℝ) {a b c : Fin 6}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (d₁ : dist (cityPoint δ origin a) (cityPoint δ origin b) ≤ 2 * δ)
    (d₂ : dist (cityPoint δ origin a) (cityPoint δ origin c) ≤ 2 * δ)
    (d₃ : dist (cityPoint δ origin b) (cityPoint δ origin c) ≤ 2 * δ) : False := by
  rw [cityPoint_dist_le_iff hδ] at d₁ d₂ d₃
  have h1 : (a.1 + 1) % 6 = b.1 ∨ (b.1 + 1) % 6 = a.1 := d₁.resolve_left hab
  have h2 : (a.1 + 1) % 6 = c.1 ∨ (c.1 + 1) % 6 = a.1 := d₂.resolve_left hac
  have h3 : (b.1 + 1) % 6 = c.1 ∨ (c.1 + 1) % 6 = b.1 := d₃.resolve_left hbc
  have hne_bc : b.1 ≠ c.1 := fun h ↦ hbc (Fin.ext h)
  omega

end CityConstruction

section ProbabilisticCounting

private lemma six_mul_choose_three_le (N : ℕ) : 6 * N.choose 3 ≤ N ^ 3 := by
  induction N with
  | zero => decide
  | succ n ih =>
    have h2 : 2 * n.choose 2 ≤ n * n := by
      rw [Nat.choose_two_right]
      have hdiv : 2 * (n * (n - 1) / 2) ≤ n * (n - 1) := Nat.mul_div_le _ 2
      have hsub : n * (n - 1) ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
      omega
    rw [Nat.choose_succ_succ]
    have hpow : (n + 1) ^ 3 = n ^ 3 + 3 * n * n + 3 * n + 1 := by ring
    nlinarith

/-- Key exponential inequality for Theorem 3.1: for every `m : ℕ`, `0 < ε`, and
`N ≤ ⌊exp (m / (27 + ε))⌋₊`, we have `C(N, 3) * (7 / 9) ^ (m / 2) < 1`. -/
lemma choose_three_mul_seven_ninths_lt_one (m : ℕ) {ε : ℝ} (hε : 0 < ε) {N : ℕ}
    (hN : N ≤ Nat.floor (Real.exp ((m : ℝ) / (27 + ε)))) :
    ((N.choose 3 : ℕ) : ℝ) * (7 / 9 : ℝ) ^ (m / 2) < 1 := by
  by_cases h3 : N < 3
  · have hch : N.choose 3 = 0 := Nat.choose_eq_zero_of_lt h3
    simp [hch]
  · push Not at h3
    have hN_le_exp : (N : ℝ) ≤ Real.exp ((m : ℝ) / 27) := by
      have h1 : (N : ℝ) ≤ Real.exp ((m : ℝ) / (27 + ε)) :=
        (Nat.cast_le.mpr hN).trans (Nat.floor_le (Real.exp_pos _).le)
      have h2 : (m : ℝ) / (27 + ε) ≤ (m : ℝ) / 27 :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg m) (by norm_num) (by linarith)
      exact h1.trans (Real.exp_le_exp.mpr h2)
    have hch_le : ((N.choose 3 : ℕ) : ℝ) ≤ Real.exp ((m : ℝ) / 9) / 6 := by
      have h6 : (6 : ℝ) * ((N.choose 3 : ℕ) : ℝ) ≤ (N : ℝ) ^ 3 := by
        exact_mod_cast six_mul_choose_three_le N
      have hpow : (N : ℝ) ^ 3 ≤ Real.exp ((m : ℝ) / 9) := by
        calc (N : ℝ) ^ 3 ≤ (Real.exp ((m : ℝ) / 27)) ^ 3 :=
              pow_le_pow_left₀ (Nat.cast_nonneg N) hN_le_exp 3
          _ = Real.exp ((3 : ℕ) * ((m : ℝ) / 27)) := (Real.exp_nat_mul _ 3).symm
          _ = Real.exp ((m : ℝ) / 9) := by push_cast; ring_nf
      linarith
    have h79 : (7 / 9 : ℝ) ^ (m / 2) ≤ Real.exp (-(2 * ((m / 2 : ℕ) : ℝ)) / 9) := by
      have hbase : (7 / 9 : ℝ) ≤ Real.exp (-2 / 9) := by
        have h := Real.add_one_le_exp (-2 / 9 : ℝ)
        linarith
      calc (7 / 9 : ℝ) ^ (m / 2) ≤ (Real.exp (-2 / 9)) ^ (m / 2) :=
            pow_le_pow_left₀ (by norm_num) hbase (m / 2)
        _ = Real.exp (((m / 2 : ℕ) : ℝ) * (-2 / 9)) := (Real.exp_nat_mul _ (m / 2)).symm
        _ = Real.exp (-(2 * ((m / 2 : ℕ) : ℝ)) / 9) := by ring_nf
    have hrem : ((m : ℝ) - 2 * ((m / 2 : ℕ) : ℝ)) / 9 ≤ 1 := by
      have hm : m ≤ 2 * (m / 2) + 1 := by omega
      have hm' : (m : ℝ) ≤ 2 * ((m / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hm
      linarith
    have hexp_prod : Real.exp ((m : ℝ) / 9) * Real.exp (-(2 * ((m / 2 : ℕ) : ℝ)) / 9) ≤
        Real.exp 1 := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      linarith
    have hprod : ((N.choose 3 : ℕ) : ℝ) * (7 / 9 : ℝ) ^ (m / 2) ≤ Real.exp 1 / 6 := by
      calc ((N.choose 3 : ℕ) : ℝ) * (7 / 9 : ℝ) ^ (m / 2)
          ≤ (Real.exp ((m : ℝ) / 9) / 6) * Real.exp (-(2 * ((m / 2 : ℕ) : ℝ)) / 9) :=
            mul_le_mul hch_le h79 (by positivity) (by positivity)
        _ = (Real.exp ((m : ℝ) / 9) * Real.exp (-(2 * ((m / 2 : ℕ) : ℝ)) / 9)) / 6 := by ring
        _ ≤ Real.exp 1 / 6 := by linarith
    have hexp1 : Real.exp 1 ≤ 4 := by
      have hneg : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
        linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
      have hmul : Real.exp (-1 / 2) * Real.exp (1 / 2) = 1 := by
        rw [← Real.exp_add]; norm_num
      have hhalf : Real.exp (1 / 2) ≤ 2 := by nlinarith [Real.exp_pos (1 / 2)]
      have hsq : Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by
        rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos (1 / 2)]
    linarith

private def nonInj3Finset : Finset (Fin 3 → Fin 3) :=
  Finset.univ.filter fun h ↦ decide (∃ a b : Fin 3, a ≠ b ∧ h a = h b) = true

private lemma card_nonInj3Finset : nonInj3Finset.card = 21 := by decide

private lemma mem_nonInj3Finset_iff (h : Fin 3 → Fin 3) :
    h ∈ nonInj3Finset ↔ ¬ Function.Injective h := by
  simp only [nonInj3Finset, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
    Function.Injective]
  push Not
  exact ⟨fun ⟨a, b, hne, heq⟩ ↦ ⟨a, b, heq, hne⟩, fun ⟨a, b, heq, hne⟩ ↦ ⟨a, b, hne, heq⟩⟩

/-- Finite-counting (probabilistic method) existence lemma (`main.tex:134-139`): whenever
`C(N, 3) * (7 / 9) ^ c < 1`, there exists an assignment `f : Fin N → Fin c → Fin 3` such that
every triple of distinct chains takes all three distinct choices in at least one city `t : Fin c`.
-/
lemma exists_triple_separating_coloring (N c : ℕ)
    (hbound : ((N.choose 3 : ℕ) : ℝ) * (7 / 9 : ℝ) ^ c < 1) :
    ∃ f : Fin N → Fin c → Fin 3,
      ∀ i j l : Fin N, i ≠ j → i ≠ l → j ≠ l →
        ∃ t : Fin c, f i t ≠ f j t ∧ f i t ≠ f l t ∧ f j t ≠ f l t := by
  classical
  let Ω := Fin N → Fin c → Fin 3
  let bad (T : Finset (Fin N)) : Finset Ω :=
    Finset.univ.filter fun f ↦
      ∀ t : Fin c, ¬ (∀ a ∈ T, ∀ b ∈ T, a ≠ b → f a t ≠ f b t)
  have hbad_card : ∀ T ∈ Finset.powersetCard 3 (Finset.univ : Finset (Fin N)),
      ((bad T).card : ℝ) = (7 / 9 : ℝ) ^ c * (Fintype.card Ω : ℝ) := by
    intro T hT
    have hTcard : T.card = 3 := (Finset.mem_powersetCard.mp hT).2
    have hN3 : 3 ≤ N := by
      have := Finset.card_le_univ T
      simp only [Fintype.card_fin] at this
      omega
    let eT : Fin 3 ≃ {x : Fin N // x ∈ T} :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hTcard])).symm
    let eSplit : Ω ≃ (Fin c → Fin 3 → Fin 3) × ({x : Fin N // x ∉ T} → Fin c → Fin 3) :=
      { toFun := fun f ↦ (fun t k ↦ f (eT k).1 t, fun x t ↦ f x.1 t)
        invFun := fun p x t ↦
          if hx : x ∈ T then p.1 t (eT.symm ⟨x, hx⟩) else p.2 ⟨x, hx⟩ t
        left_inv := fun f ↦ by
          funext x t
          by_cases hx : x ∈ T
          · simp [hx]
          · simp [hx]
        right_inv := fun ⟨g, h⟩ ↦ by
          refine Prod.ext ?_ ?_
          · funext t k
            have hk : (eT k).1 ∈ T := (eT k).2
            simp [hk]
          · funext ⟨x, hx⟩ t
            simp [hx] }
    let bad3 : Finset (Fin c → Fin 3 → Fin 3) := Fintype.piFinset fun _ : Fin c ↦ nonInj3Finset
    have hmap : bad T = (bad3 ×ˢ (Finset.univ : Finset ({x : Fin N // x ∉ T} → Fin c → Fin 3))).map
        eSplit.symm.toEmbedding := by
      ext f
      simp only [bad, bad3, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Finset.mem_product, Fintype.mem_piFinset, mem_nonInj3Finset_iff, Equiv.coe_toEmbedding]
      constructor
      · intro hf
        refine ⟨eSplit f, ⟨fun t ↦ ?_, trivial⟩, eSplit.symm_apply_apply f⟩
        intro hinj
        apply hf t
        intro a ha b hb hab hfeq
        have hka : (eT (eT.symm ⟨a, ha⟩)).1 = a := by simp
        have hkb : (eT (eT.symm ⟨b, hb⟩)).1 = b := by simp
        have heq := hinj (a₁ := eT.symm ⟨a, ha⟩) (a₂ := eT.symm ⟨b, hb⟩)
          (by simpa [eSplit, hka, hkb] using hfeq)
        exact hab (congrArg Subtype.val (eT.symm.injective heq))
      · rintro ⟨⟨g, h⟩, ⟨hg, -⟩, rfl⟩ t hinj
        apply hg t
        intro k₁ k₂ hgeq
        by_contra hne
        have hne' : (eT k₁).1 ≠ (eT k₂).1 := fun h ↦ hne (eT.injective (Subtype.ext h))
        apply hinj (eT k₁).1 (eT k₁).2 (eT k₂).1 (eT k₂).2 hne'
        have h1 : (eT k₁).1 ∈ T := (eT k₁).2
        have h2 : (eT k₂).1 ∈ T := (eT k₂).2
        simpa [eSplit, h1, h2] using hgeq
    have hcard_compl : Fintype.card {x : Fin N // x ∉ T} = N - 3 := by
      have hc : (Finset.univ.filter fun x : Fin N ↦ x ∉ T).card = N - 3 := by
        have h := Finset.card_sdiff_of_subset (Finset.subset_univ T)
        have hsub : Finset.univ.filter (fun x : Fin N ↦ x ∉ T) = Finset.univ \ T := by
          ext x; simp
        rw [hsub, h, Finset.card_univ, Fintype.card_fin, hTcard]
      simpa [Fintype.card_subtype] using hc
    have hcard_nat : (bad T).card = 21 ^ c * (3 ^ c) ^ (N - 3) := by
      rw [hmap, Finset.card_map, Finset.card_product, Fintype.card_piFinset,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, card_nonInj3Finset,
        Finset.card_univ, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_fin, hcard_compl]
    have hΩ : Fintype.card Ω = (3 ^ c) ^ N := by
      simp [Ω]
    have hpow_id : (27 : ℕ) ^ c * (3 ^ c) ^ (N - 3) = (3 ^ c) ^ N := by
      have h27 : (27 : ℕ) ^ c = (3 ^ c) ^ 3 := by
        rw [show (27 : ℕ) = 3 ^ 3 by norm_num, ← pow_mul, ← pow_mul, mul_comm]
      rw [h27, ← pow_add, Nat.add_sub_of_le hN3]
    have hnat_mul : (27 : ℕ) ^ c * (bad T).card = 21 ^ c * Fintype.card Ω := by
      rw [hcard_nat, hΩ, ← hpow_id]; ring
    have hreal_mul : (27 : ℝ) ^ c * ((bad T).card : ℝ) = (21 : ℝ) ^ c * (Fintype.card Ω : ℝ) := by
      exact_mod_cast hnat_mul
    have h27_ne : (27 : ℝ) ^ c ≠ 0 := by positivity
    have h79_eq : (7 / 9 : ℝ) ^ c = (21 : ℝ) ^ c / (27 : ℝ) ^ c := by
      rw [← div_pow]; norm_num
    rw [h79_eq, div_mul_eq_mul_div, ← hreal_mul, mul_div_cancel_left₀ _ h27_ne]
  let unionBad : Finset Ω := (Finset.powersetCard 3 (Finset.univ : Finset (Fin N))).biUnion bad
  have hΩ_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := by
    have : 0 < Fintype.card Ω := by
      simp [Ω]
    exact_mod_cast this
  have hunion_lt : (unionBad.card : ℝ) < (Fintype.card Ω : ℝ) := by
    have hle : (unionBad.card : ℝ) ≤
        ∑ T ∈ Finset.powersetCard 3 (Finset.univ : Finset (Fin N)), ((bad T).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    calc (unionBad.card : ℝ)
        ≤ ∑ T ∈ Finset.powersetCard 3 (Finset.univ : Finset (Fin N)), ((bad T).card : ℝ) := hle
      _ = ∑ _T ∈ Finset.powersetCard 3 (Finset.univ : Finset (Fin N)),
            (7 / 9 : ℝ) ^ c * (Fintype.card Ω : ℝ) := Finset.sum_congr rfl hbad_card
      _ = ((N.choose 3 : ℕ) : ℝ) * (7 / 9 : ℝ) ^ c * (Fintype.card Ω : ℝ) := by
            rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, mul_assoc]
      _ < 1 * (Fintype.card Ω : ℝ) := mul_lt_mul_of_pos_right hbound hΩ_pos
      _ = (Fintype.card Ω : ℝ) := one_mul _
  have hunion_ne : unionBad ≠ Finset.univ := by
    intro heq
    rw [heq, Finset.card_univ] at hunion_lt
    exact lt_irrefl _ hunion_lt
  obtain ⟨f, hf_not⟩ : ∃ f : Ω, f ∉ unionBad := by
    by_contra hall
    push Not at hall
    exact hunion_ne (Finset.eq_univ_of_forall hall)
  refine ⟨f, fun i j l hij hil hjl ↦ ?_⟩
  let T : Finset (Fin N) := {i, j, l}
  have hT_mem : T ∈ Finset.powersetCard 3 (Finset.univ : Finset (Fin N)) := by
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hjl]
    · simp [hij, hil]
  have hf_not_T : f ∉ bad T := fun hmem ↦ hf_not (Finset.mem_biUnion.mpr ⟨T, hT_mem, hmem⟩)
  simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and] at hf_not_T
  push Not at hf_not_T
  obtain ⟨t, ht⟩ := hf_not_T
  exact ⟨t,
    ht i (by simp [T]) j (by simp [T]) hij,
    ht i (by simp [T]) l (by simp [T]) hil,
    ht j (by simp [T]) l (by simp [T]) hjl⟩

end ProbabilisticCounting

section LowerBoundTheorem

/-- **Theorem 3.1** (`\label{thm:lower_bound}`, `main.tex:117-140`): for every `n, m : ℕ`, radius
`δ > 0`, and constant `ε > 0`, there exists a placement of `n` restaurant chains with `m` stores
each in `(ℝ × ℝ, L_∞)` such that any two chains can be `δ`-satisfied by a single supermarket chain,
yet every `k` supermarket chains `δ`-satisfying all `n` chains must satisfy
`k ≥ min(n, ⌊exp(m / (27 + ε))⌋) / 2`. -/
theorem exists_lower_bound_placement (n m : ℕ) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ R : Fin n → Fin m → ℝ × ℝ,
      PairwiseSatisfiable δ R ∧
      ∀ k : ℕ, SatisfiableByK δ R k →
        ((min n (Nat.floor (Real.exp ((m : ℝ) / (27 + ε)))) : ℕ) : ℝ) / 2 ≤ (k : ℝ) := by
  classical
  let N : ℕ := min n (Nat.floor (Real.exp ((m : ℝ) / (27 + ε))))
  by_cases hN2 : N ≤ 2
  · refine ⟨fun _ _ ↦ (0, 0), fun _ _ ↦ ⟨fun _ ↦ (0, 0),
      ⟨Equiv.refl _, fun _ ↦ by rw [dist_self]; exact hδ.le⟩,
      ⟨Equiv.refl _, fun _ ↦ by rw [dist_self]; exact hδ.le⟩⟩, fun k hsat ↦ ?_⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hN0 : N = 0 := by simp [N]
      change (N : ℝ) / 2 ≤ (k : ℝ)
      rw [hN0]; simp
    · obtain ⟨assign, -, -⟩ := hsat
      have hk1 : 1 ≤ k := Nat.pos_of_ne_zero fun hk0 ↦ by
        subst hk0; exact Fin.elim0 (assign ⟨0, hn⟩)
      have hN2' : (N : ℝ) ≤ 2 := by exact_mod_cast hN2
      have hk1' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      linarith
  · push Not at hN2
    have hNn : N ≤ n := min_le_left _ _
    have hNfloor : N ≤ Nat.floor (Real.exp ((m : ℝ) / (27 + ε))) := min_le_right _ _
    have hbound := choose_three_mul_seven_ninths_lt_one m hε hNfloor
    obtain ⟨f, hf⟩ := exists_triple_separating_coloring N (m / 2) hbound
    let c : ℕ := m / 2
    let fExt : Fin n → Fin c → Fin 3 := fun i t ↦
      if hi : i.1 < N then f ⟨i.1, hi⟩ t else f ⟨0, by omega⟩ t
    let cityOrigin (t : Fin c) : ℝ × ℝ := (10 * δ * ((t.1 : ℝ) + 1), 0)
    let R : Fin n → Fin m → ℝ × ℝ := fun i j ↦
      if hj : j.1 < 2 * c then
        cityAntipodal δ (cityOrigin ⟨j.1 / 2, by omega⟩)
          (fExt i ⟨j.1 / 2, by omega⟩) ⟨j.1 % 2, Nat.mod_lt _ (by decide)⟩
      else (0, 0)
    have hpair : PairwiseSatisfiable δ R := by
      intro i₁ i₂
      have hcity : ∀ t : Fin c, ∃ st : Fin 2 → ℝ × ℝ,
          SatisfiesChain δ (cityAntipodal δ (cityOrigin t) (fExt i₁ t)) st ∧
          SatisfiesChain δ (cityAntipodal δ (cityOrigin t) (fExt i₂ t)) st :=
        fun t ↦ cityAntipodal_pair_satisfiable hδ (cityOrigin t) (fExt i₁ t) (fExt i₂ t)
      choose st hst₁ hst₂ using hcity
      choose σ₁ hσ₁ using hst₁
      choose σ₂ hσ₂ using hst₂
      let s : Fin m → ℝ × ℝ := fun j ↦
        if hj : j.1 < 2 * c then
          st ⟨j.1 / 2, by omega⟩ ⟨j.1 % 2, Nat.mod_lt _ (by decide)⟩
        else (0, 0)
      have hsat_side : ∀ (idx : Fin n) (σ : ∀ t : Fin c, Equiv.Perm (Fin 2)),
          (∀ (t : Fin c) (b : Fin 2),
            dist (st t b) (cityAntipodal δ (cityOrigin t) (fExt idx t) (σ t b)) ≤ δ) →
          SatisfiesChain δ (R idx) s := by
        intro idx σ hσ
        let τ : Equiv.Perm (Fin m) :=
          { toFun := fun j ↦
              if hj : j.1 < 2 * c then
                ⟨2 * (j.1 / 2) + (σ ⟨j.1 / 2, by omega⟩ ⟨j.1 % 2, Nat.mod_lt _ (by decide)⟩).1,
                  by omega⟩
              else j
            invFun := fun j ↦
              if hj : j.1 < 2 * c then
                ⟨2 * (j.1 / 2) +
                  ((σ ⟨j.1 / 2, by omega⟩).symm ⟨j.1 % 2, Nat.mod_lt _ (by decide)⟩).1,
                  by omega⟩
              else j
            left_inv := fun j ↦ by
              by_cases hj : j.1 < 2 * c
              · have hj' : 2 * (j.1 / 2) +
                    (σ ⟨j.1 / 2, by omega⟩ ⟨j.1 % 2, Nat.mod_lt _ (by decide)⟩).1 < 2 * c := by
                  omega
                have hdiv : (2 * (j.1 / 2) +
                    (σ ⟨j.1 / 2, by omega⟩ ⟨j.1 % 2, Nat.mod_lt _ (by decide)⟩).1) / 2 =
                    j.1 / 2 := by omega
                have hmod : (2 * (j.1 / 2) +
                    (σ ⟨j.1 / 2, by omega⟩ ⟨j.1 % 2, Nat.mod_lt _ (by decide)⟩).1) % 2 =
                    (σ ⟨j.1 / 2, by omega⟩ ⟨j.1 % 2, Nat.mod_lt _ (by decide)⟩).1 := by omega
                apply Fin.ext
                simp only [hj, hj', ↓reduceDIte]
                have hfin1 : (⟨(2 * (j.1 / 2) +
                    (σ ⟨j.1 / 2, by omega⟩ ⟨j.1 % 2, Nat.mod_lt _ (by decide)⟩).1) / 2,
                    by omega⟩ : Fin c) = ⟨j.1 / 2, by omega⟩ := Fin.ext hdiv
                have hfin2 : (⟨(2 * (j.1 / 2) +
                    (σ ⟨j.1 / 2, by omega⟩ ⟨j.1 % 2, Nat.mod_lt _ (by decide)⟩).1) % 2,
                    Nat.mod_lt _ (by decide)⟩ : Fin 2) =
                    σ ⟨j.1 / 2, by omega⟩ ⟨j.1 % 2, Nat.mod_lt _ (by decide)⟩ := Fin.ext hmod
                rw [hfin1, hfin2, Equiv.symm_apply_apply, hdiv]
                dsimp only
                omega
              · simp [hj]
            right_inv := fun j ↦ by
              by_cases hj : j.1 < 2 * c
              · have hj' : 2 * (j.1 / 2) +
                    ((σ ⟨j.1 / 2, by omega⟩).symm ⟨j.1 % 2, Nat.mod_lt _ (by decide)⟩).1 <
                    2 * c := by omega
                have hdiv : (2 * (j.1 / 2) +
                    ((σ ⟨j.1 / 2, by omega⟩).symm ⟨j.1 % 2, Nat.mod_lt _ (by decide)⟩).1) / 2 =
                    j.1 / 2 := by omega
                have hmod : (2 * (j.1 / 2) +
                    ((σ ⟨j.1 / 2, by omega⟩).symm ⟨j.1 % 2, Nat.mod_lt _ (by decide)⟩).1) % 2 =
                    ((σ ⟨j.1 / 2, by omega⟩).symm ⟨j.1 % 2, Nat.mod_lt _ (by decide)⟩).1 := by
                  omega
                apply Fin.ext
                simp only [hj, hj', ↓reduceDIte]
                have hfin1 : (⟨(2 * (j.1 / 2) +
                    ((σ ⟨j.1 / 2, by omega⟩).symm ⟨j.1 % 2, Nat.mod_lt _ (by decide)⟩).1) / 2,
                    by omega⟩ : Fin c) = ⟨j.1 / 2, by omega⟩ := Fin.ext hdiv
                have hfin2 : (⟨(2 * (j.1 / 2) +
                    ((σ ⟨j.1 / 2, by omega⟩).symm ⟨j.1 % 2, Nat.mod_lt _ (by decide)⟩).1) % 2,
                    Nat.mod_lt _ (by decide)⟩ : Fin 2) =
                    (σ ⟨j.1 / 2, by omega⟩).symm ⟨j.1 % 2, Nat.mod_lt _ (by decide)⟩ :=
                  Fin.ext hmod
                rw [hfin1, hfin2, Equiv.apply_symm_apply, hdiv]
                dsimp only
                omega
              · simp [hj] }
        refine ⟨τ, fun j ↦ ?_⟩
        by_cases hj : j.1 < 2 * c
        · have hj' : (τ j).1 < 2 * c := by dsimp [τ]; simp only [hj, ↓reduceDIte]; omega
          have hdiv : (τ j).1 / 2 = j.1 / 2 := by dsimp [τ]; simp only [hj, ↓reduceDIte]; omega
          have hmod : (τ j).1 % 2 =
              (σ ⟨j.1 / 2, by omega⟩ ⟨j.1 % 2, Nat.mod_lt _ (by decide)⟩).1 := by
            dsimp [τ]; simp only [hj, ↓reduceDIte]; omega
          dsimp only [R, s]
          simp only [hj, hj', ↓reduceDIte]
          have hfin1 : (⟨(τ j).1 / 2, by omega⟩ : Fin c) = ⟨j.1 / 2, by omega⟩ := Fin.ext hdiv
          have hfin2 : (⟨(τ j).1 % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) =
              σ ⟨j.1 / 2, by omega⟩ ⟨j.1 % 2, Nat.mod_lt _ (by decide)⟩ := Fin.ext hmod
          rw [hfin1, hfin2]
          exact hσ ⟨j.1 / 2, by omega⟩ ⟨j.1 % 2, Nat.mod_lt _ (by decide)⟩
        · have hτj : τ j = j := by dsimp [τ]; simp [hj]
          rw [hτj]
          dsimp only [R, s]
          simp only [hj, ↓reduceDIte, dist_self]
          exact hδ.le
      exact ⟨s, hsat_side i₁ σ₁ hσ₁, hsat_side i₂ σ₂ hσ₂⟩
    have hx_bounds : ∀ (t : Fin c) (p : Fin 6),
        10 * δ * ((t.1 : ℝ) + 1) - 2 * δ ≤ (cityPoint δ (cityOrigin t) p).1 ∧
        (cityPoint δ (cityOrigin t) p).1 ≤ 10 * δ * ((t.1 : ℝ) + 1) + 2 * δ := by
      intro t p
      have hup : |(unitCityPoint p).1| ≤ 2 := by
        fin_cases p <;> simp only [unitCityPoint] <;> norm_num
      rcases abs_le.mp hup with ⟨hlo, hhi⟩
      simp only [cityPoint, cityOrigin]
      constructor <;> nlinarith
    have hsame_city : ∀ (i₁ i₂ : Fin n) (j₁ j₂ : Fin m) (hj₁ : j₁.1 < 2 * c),
        dist (R i₁ j₁) (R i₂ j₂) ≤ 2 * δ →
        ∃ hj₂ : j₂.1 < 2 * c, j₂.1 / 2 = j₁.1 / 2 := by
      intro i₁ i₂ j₁ j₂ hj₁ hdist
      have hdx : |(R i₁ j₁).1 - (R i₂ j₂).1| ≤ 2 * δ := (dist_plane_le_iff.mp hdist).1
      rcases abs_le.mp hdx with ⟨hd1, hd2⟩
      have hb₁ := hx_bounds ⟨j₁.1 / 2, by omega⟩
        ⟨(fExt i₁ ⟨j₁.1 / 2, by omega⟩).1 + 3 * (j₁.1 % 2), by omega⟩
      have hR₁ : (R i₁ j₁).1 = (cityPoint δ (cityOrigin ⟨j₁.1 / 2, by omega⟩)
          ⟨(fExt i₁ ⟨j₁.1 / 2, by omega⟩).1 + 3 * (j₁.1 % 2), by omega⟩).1 := by
        simp [R, hj₁, cityAntipodal]
      rw [← hR₁] at hb₁
      by_cases hj₂ : j₂.1 < 2 * c
      · refine ⟨hj₂, ?_⟩
        have hb₂ := hx_bounds ⟨j₂.1 / 2, by omega⟩
          ⟨(fExt i₂ ⟨j₂.1 / 2, by omega⟩).1 + 3 * (j₂.1 % 2), by omega⟩
        have hR₂ : (R i₂ j₂).1 = (cityPoint δ (cityOrigin ⟨j₂.1 / 2, by omega⟩)
            ⟨(fExt i₂ ⟨j₂.1 / 2, by omega⟩).1 + 3 * (j₂.1 % 2), by omega⟩).1 := by
          simp [R, hj₂, cityAntipodal]
        rw [← hR₂] at hb₂
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hstep : ((j₂.1 / 2 : ℕ) : ℝ) + 1 ≤ ((j₁.1 / 2 : ℕ) : ℝ) := by exact_mod_cast hlt
          nlinarith
        · have hstep : ((j₁.1 / 2 : ℕ) : ℝ) + 1 ≤ ((j₂.1 / 2 : ℕ) : ℝ) := by exact_mod_cast hgt
          nlinarith
      · have hR₂ : (R i₂ j₂).1 = 0 := by simp [R, hj₂]
        have ht0 : (0 : ℝ) ≤ ((j₁.1 / 2 : ℕ) : ℝ) := Nat.cast_nonneg _
        nlinarith
    have hno_triple : ∀ (i₁ i₂ i₃ : Fin N), i₁ ≠ i₂ → i₁ ≠ i₃ → i₂ ≠ i₃ →
        ∀ s : Fin m → ℝ × ℝ,
          ¬ (SatisfiesChain δ (R ⟨i₁.1, by omega⟩) s ∧
             SatisfiesChain δ (R ⟨i₂.1, by omega⟩) s ∧
             SatisfiesChain δ (R ⟨i₃.1, by omega⟩) s) := by
      rintro i₁ i₂ i₃ h12 h13 h23 s ⟨⟨σ₁, hσ₁⟩, ⟨σ₂, hσ₂⟩, ⟨σ₃, hσ₃⟩⟩
      obtain ⟨t, ht12, ht13, ht23⟩ := hf i₁ i₂ i₃ h12 h13 h23
      let j₁ : Fin m := ⟨2 * t.1, by omega⟩
      let q : Fin m := σ₁.symm j₁
      let j₂ : Fin m := σ₂ q
      let j₃ : Fin m := σ₃ q
      have hsq₁ : dist (s q) (R ⟨i₁.1, by omega⟩ j₁) ≤ δ := by
        simpa [q] using hσ₁ q
      have hsq₂ : dist (s q) (R ⟨i₂.1, by omega⟩ j₂) ≤ δ := hσ₂ q
      have hsq₃ : dist (s q) (R ⟨i₃.1, by omega⟩ j₃) ≤ δ := hσ₃ q
      have hd12 : dist (R ⟨i₁.1, by omega⟩ j₁) (R ⟨i₂.1, by omega⟩ j₂) ≤ 2 * δ := by
        calc dist _ _ ≤ dist (R ⟨i₁.1, by omega⟩ j₁) (s q) + dist (s q) (R ⟨i₂.1, by omega⟩ j₂) :=
              dist_triangle _ _ _
          _ = dist (s q) (R ⟨i₁.1, by omega⟩ j₁) + dist (s q) (R ⟨i₂.1, by omega⟩ j₂) := by
              rw [dist_comm (R _ _)]
          _ ≤ δ + δ := add_le_add hsq₁ hsq₂
          _ = 2 * δ := by linarith
      have hd13 : dist (R ⟨i₁.1, by omega⟩ j₁) (R ⟨i₃.1, by omega⟩ j₃) ≤ 2 * δ := by
        calc dist _ _ ≤ dist (R ⟨i₁.1, by omega⟩ j₁) (s q) + dist (s q) (R ⟨i₃.1, by omega⟩ j₃) :=
              dist_triangle _ _ _
          _ = dist (s q) (R ⟨i₁.1, by omega⟩ j₁) + dist (s q) (R ⟨i₃.1, by omega⟩ j₃) := by
              rw [dist_comm (R _ _)]
          _ ≤ δ + δ := add_le_add hsq₁ hsq₃
          _ = 2 * δ := by linarith
      have hd23 : dist (R ⟨i₂.1, by omega⟩ j₂) (R ⟨i₃.1, by omega⟩ j₃) ≤ 2 * δ := by
        calc dist _ _ ≤ dist (R ⟨i₂.1, by omega⟩ j₂) (s q) + dist (s q) (R ⟨i₃.1, by omega⟩ j₃) :=
              dist_triangle _ _ _
          _ = dist (s q) (R ⟨i₂.1, by omega⟩ j₂) + dist (s q) (R ⟨i₃.1, by omega⟩ j₃) := by
              rw [dist_comm (R _ _)]
          _ ≤ δ + δ := add_le_add hsq₂ hsq₃
          _ = 2 * δ := by linarith
      have hj₁ : j₁.1 < 2 * c := by dsimp [j₁]; omega
      obtain ⟨hj₂, hdiv₂⟩ := hsame_city _ _ j₁ j₂ hj₁ hd12
      obtain ⟨hj₃, hdiv₃⟩ := hsame_city _ _ j₁ j₃ hj₁ hd13
      have hdiv₁ : j₁.1 / 2 = t.1 := by dsimp [j₁]; omega
      let a₁ : Fin 6 := ⟨(f i₁ t).1 + 3 * (j₁.1 % 2), by omega⟩
      let a₂ : Fin 6 := ⟨(f i₂ t).1 + 3 * (j₂.1 % 2), by omega⟩
      let a₃ : Fin 6 := ⟨(f i₃ t).1 + 3 * (j₃.1 % 2), by omega⟩
      have hR₁_eq : R ⟨i₁.1, by omega⟩ j₁ = cityPoint δ (cityOrigin t) a₁ := by
        have ht1 : (⟨j₁.1 / 2, by omega⟩ : Fin c) = t := Fin.ext hdiv₁
        simp only [R, hj₁, ↓reduceDIte, ht1, cityAntipodal, fExt, i₁.2, a₁]
      have hR₂_eq : R ⟨i₂.1, by omega⟩ j₂ = cityPoint δ (cityOrigin t) a₂ := by
        have ht2 : (⟨j₂.1 / 2, by omega⟩ : Fin c) = t := Fin.ext (hdiv₂.trans hdiv₁)
        simp only [R, hj₂, ↓reduceDIte, ht2, cityAntipodal, fExt, i₂.2, a₂]
      have hR₃_eq : R ⟨i₃.1, by omega⟩ j₃ = cityPoint δ (cityOrigin t) a₃ := by
        have ht3 : (⟨j₃.1 / 2, by omega⟩ : Fin c) = t := Fin.ext (hdiv₃.trans hdiv₁)
        simp only [R, hj₃, ↓reduceDIte, ht3, cityAntipodal, fExt, i₃.2, a₃]
      rw [hR₁_eq, hR₂_eq] at hd12
      rw [hR₁_eq, hR₃_eq] at hd13
      rw [hR₂_eq, hR₃_eq] at hd23
      have ha12 : a₁ ≠ a₂ := fun h ↦ ht12 (Fin.ext (by
        have hv := congrArg Fin.val h; dsimp [a₁, a₂] at hv; omega))
      have ha13 : a₁ ≠ a₃ := fun h ↦ ht13 (Fin.ext (by
        have hv := congrArg Fin.val h; dsimp [a₁, a₃] at hv; omega))
      have ha23 : a₂ ≠ a₃ := fun h ↦ ht23 (Fin.ext (by
        have hv := congrArg Fin.val h; dsimp [a₂, a₃] at hv; omega))
      exact cityPoint_no_triangle hδ (cityOrigin t) ha12 ha13 ha23 hd12 hd13 hd23
    refine ⟨R, hpair, fun k ⟨assign, s, hs⟩ ↦ ?_⟩
    have hfiber : ∀ g : Fin k,
        (Finset.univ.filter fun i : Fin N ↦ assign ⟨i.1, by omega⟩ = g).card ≤ 2 := by
      intro g
      by_contra hgt
      push Not at hgt
      let F := Finset.univ.filter fun i : Fin N ↦ assign ⟨i.1, by omega⟩ = g
      have h3F : 3 ≤ F.card := by dsimp [F]; omega
      obtain ⟨i₁, hi₁⟩ := Finset.card_pos.mp (by omega : 0 < F.card)
      have h2F : 2 ≤ (F.erase i₁).card := by
        rw [Finset.card_erase_of_mem hi₁]; omega
      obtain ⟨i₂, hi₂⟩ := Finset.card_pos.mp (by omega : 0 < (F.erase i₁).card)
      have h1F : 1 ≤ ((F.erase i₁).erase i₂).card := by
        rw [Finset.card_erase_of_mem hi₂]; omega
      obtain ⟨i₃, hi₃⟩ := Finset.card_pos.mp (by omega : 0 < ((F.erase i₁).erase i₂).card)
      have hi₂' : i₂ ∈ F := Finset.mem_of_mem_erase hi₂
      have hi₃' : i₃ ∈ F := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi₃)
      have h21 : i₂ ≠ i₁ := (Finset.mem_erase.mp hi₂).1
      have h32 : i₃ ≠ i₂ := (Finset.mem_erase.mp hi₃).1
      have h31 : i₃ ≠ i₁ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hi₃)).1
      have ha1 : assign ⟨i₁.1, by omega⟩ = g := (Finset.mem_filter.mp hi₁).2
      have ha2 : assign ⟨i₂.1, by omega⟩ = g := (Finset.mem_filter.mp hi₂').2
      have ha3 : assign ⟨i₃.1, by omega⟩ = g := (Finset.mem_filter.mp hi₃').2
      exact hno_triple i₁ i₂ i₃ h21.symm h31.symm h32.symm (s g)
        ⟨ha1 ▸ hs ⟨i₁.1, by omega⟩, ha2 ▸ hs ⟨i₂.1, by omega⟩, ha3 ▸ hs ⟨i₃.1, by omega⟩⟩
    have hsum_eq : ∑ g : Fin k,
        (Finset.univ.filter fun i : Fin N ↦ assign ⟨i.1, by omega⟩ = g).card = N := by
      have h := Finset.card_eq_sum_card_fiberwise (f := fun i : Fin N ↦ assign ⟨i.1, by omega⟩)
        (s := Finset.univ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
      simpa using h.symm
    have hN_le : N ≤ 2 * k := by
      calc N = ∑ g : Fin k,
              (Finset.univ.filter fun i : Fin N ↦ assign ⟨i.1, by omega⟩ = g).card := hsum_eq.symm
        _ ≤ ∑ _g : Fin k, 2 := Finset.sum_le_sum fun g _ ↦ hfiber g
        _ = 2 * k := by simp [mul_comm]
    have hN_le' : (N : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast hN_le
    linarith

end LowerBoundTheorem

end Papers.arxiv_2503_02715
