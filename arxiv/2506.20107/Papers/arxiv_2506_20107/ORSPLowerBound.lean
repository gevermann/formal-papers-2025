module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroki Shibata, Yuto Nakashima, Yutaro
   Yamaguchi, Shunsuke Inenaga, "LZBE: an LZ-style compressor supporting $O(\log n)$-time random
   access", arXiv:2506.20107, https://arxiv.org/abs/2506.20107. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.Nat.InverseAckermann
public import Papers.arxiv_2506_20107.GrammarORSP
public import Papers.arxiv_2506_20107.IntervalCircuit
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# ORSP Lower Bound (`lem:ORSP_lowerbound`) and Grammar Separation (`thm:LZSE_grammar_differ`)

This module constructs the Ackermann-indexed Chazelle–Rosenberg (1991) hard query family
`(ackN, ackQ)` over `IntervalCircuit`, proving `lem:ORSP_lowerbound` (`main.tex:289-291`) for every
`m ≥ 578` (`m * Nat.inverseAckermann m ≤ 32 * minSemigroupOps Q`), and combines it with
`lem:grammar_ORSP` (`GrammarORSP.lean`) to prove `thm:LZSE_grammar_differ`
(`main.tex:274-276, 336-344`).
-/

namespace Papers.arxiv_2506_20107

public section

/-! ## Explicit Ackermann-Indexed Hard Query Family `(ackN, ackQ)` -/

/-- Domain sizes `ackN i' j'` (0-indexed: `i = i' + 1`, `j = j' + 1`) of the Chazelle–Rosenberg
hard ORSP query family. -/
private def ackN : ℕ → ℕ → ℕ
  | 0, j' => 2 * j' + 4
  | i' + 1, 0 => ackN i' (2 ^ (i' + 4) - 1) * (2 ^ (i' + 4) + 1)
  | i' + 1, j' + 1 =>
    let s := ackN (i' + 1) j'
    ackN i' (s - 1) * (s + 1)

private theorem ackN_ge_four : ∀ i' j', 4 ≤ ackN i' j' := by
  intro i'
  induction i' with
  | zero => intro j'; simp only [ackN]; omega
  | succ i' ih =>
    intro j'
    induction j' with
    | zero =>
      simp only [ackN]
      have h1 := ih (2 ^ (i' + 4) - 1)
      have h2 : 1 ≤ 2 ^ (i' + 4) := Nat.one_le_two_pow
      nlinarith
    | succ j' ihj =>
      simp only [ackN]
      have h1 := ih (ackN (i' + 1) j' - 1)
      nlinarith

/-- Rank of `(u, v)` among queries in `Q` sharing left endpoint `u`. -/
private def rankInFiber (Q : Finset (ℕ × ℕ)) (u v : ℕ) : ℕ :=
  (Q.filter (fun e ↦ e.1 = u ∧ e.2 < v)).card

private theorem rankInFiber_lt {Q : Finset (ℕ × ℕ)} {s u v : ℕ}
    (hdeg : ∀ x, (Q.filter (fun e ↦ e.1 = x)).card ≤ s) (hmem : (u, v) ∈ Q) :
    rankInFiber Q u v < s := by
  have hsub : Q.filter (fun e ↦ e.1 = u ∧ e.2 < v) ⊂ Q.filter (fun e ↦ e.1 = u) := by
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨(u, v), Finset.mem_filter.mpr ⟨hmem, rfl⟩,
        fun h ↦ by have := (Finset.mem_filter.mp h).2.2; omega⟩
    · intro e he
      rcases Finset.mem_filter.mp he with ⟨heQ, he1, _⟩
      exact Finset.mem_filter.mpr ⟨heQ, he1⟩
  exact lt_of_lt_of_le (Finset.card_lt_card hsub) (hdeg u)

private theorem rankInFiber_strictMono {Q : Finset (ℕ × ℕ)} {u v₁ v₂ : ℕ}
    (h1 : (u, v₁) ∈ Q) (hlt : v₁ < v₂) :
    rankInFiber Q u v₁ < rankInFiber Q u v₂ := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨(u, v₁), Finset.mem_filter.mpr ⟨h1, rfl, hlt⟩,
      fun h ↦ by have := (Finset.mem_filter.mp h).2.2; omega⟩
  · intro e he
    rcases Finset.mem_filter.mp he with ⟨heQ, he1, he2⟩
    exact Finset.mem_filter.mpr ⟨heQ, he1, lt_trans he2 hlt⟩

/-- Lift a coarse query set `Q` of left-degree `≤ s` into `[0, B * (s + 1))` with pairwise
distinct non-separator left endpoints (`% (s + 1) < s`). -/
private def liftQueries (s : ℕ) (Q : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  Q.image (fun e ↦ (e.1 * (s + 1) + rankInFiber Q e.1 e.2, e.2 * (s + 1)))

private theorem liftQueries_fst_inj {s : ℕ} {Q : Finset (ℕ × ℕ)}
    (hdeg : ∀ x, (Q.filter (fun e ↦ e.1 = x)).card ≤ s)
    {e₁ e₂ : ℕ × ℕ} (h1 : e₁ ∈ Q) (h2 : e₂ ∈ Q)
    (heq : e₁.1 * (s + 1) + rankInFiber Q e₁.1 e₁.2 =
      e₂.1 * (s + 1) + rankInFiber Q e₂.1 e₂.2) :
    e₁ = e₂ := by
  have hr1 : rankInFiber Q e₁.1 e₁.2 < s := rankInFiber_lt hdeg h1
  have hr2 : rankInFiber Q e₂.1 e₂.2 < s := rankInFiber_lt hdeg h2
  have hu : e₁.1 = e₂.1 := by
    have hdiv1 : (e₁.1 * (s + 1) + rankInFiber Q e₁.1 e₁.2) / (s + 1) = e₁.1 := by
      rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
    have hdiv2 : (e₂.1 * (s + 1) + rankInFiber Q e₂.1 e₂.2) / (s + 1) = e₂.1 := by
      rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
    rw [← hdiv1, ← hdiv2, heq]
  have hreq : rankInFiber Q e₁.1 e₁.2 = rankInFiber Q e₁.1 e₂.2 := by
    rw [← hu] at heq; omega
  have hv : e₁.2 = e₂.2 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1' : (e₁.1, e₁.2) ∈ Q := h1
      have := rankInFiber_strictMono h1' hlt; omega
    · have h2' : (e₁.1, e₂.2) ∈ Q := by rw [hu]; exact h2
      have := rankInFiber_strictMono h2' hgt; omega
  exact Prod.ext hu hv

private theorem card_liftQueries {s : ℕ} {Q : Finset (ℕ × ℕ)}
    (hdeg : ∀ x, (Q.filter (fun e ↦ e.1 = x)).card ≤ s) :
    (liftQueries s Q).card = Q.card :=
  Finset.card_image_of_injOn fun _ h1 _ h2 h ↦ liftQueries_fst_inj hdeg h1 h2 (congrArg Prod.fst h)

private theorem card_liftQueries_fst {s : ℕ} {Q : Finset (ℕ × ℕ)}
    (hdeg : ∀ x, (Q.filter (fun e ↦ e.1 = x)).card ≤ s) :
    ((liftQueries s Q).image Prod.fst).card = Q.card := by
  simp only [liftQueries, Finset.image_image]
  exact Finset.card_image_of_injOn fun _ h1 _ h2 h ↦ liftQueries_fst_inj hdeg h1 h2 h

private theorem liftQueries_deg_le_one {s : ℕ} {Q : Finset (ℕ × ℕ)}
    (hdeg : ∀ x, (Q.filter (fun e ↦ e.1 = x)).card ≤ s) (x : ℕ) :
    ((liftQueries s Q).filter (fun e ↦ e.1 = x)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro p hp q hq
  rcases Finset.mem_filter.mp hp with ⟨hpL, hpx⟩
  rcases Finset.mem_filter.mp hq with ⟨hqL, hqx⟩
  rcases Finset.mem_image.mp hpL with ⟨e₁, he1, rfl⟩
  rcases Finset.mem_image.mp hqL with ⟨e₂, he2, rfl⟩
  have hfst : e₁.1 * (s + 1) + rankInFiber Q e₁.1 e₁.2 =
      e₂.1 * (s + 1) + rankInFiber Q e₂.1 e₂.2 := hpx.trans hqx.symm
  have he := liftQueries_fst_inj hdeg he1 he2 hfst
  rw [he]

/-- Explicit hard query sets `ackQ i' j' ⊆ [0, ackN i' j')²` (0-indexed: `i = i' + 1`,
`j = j' + 1`). -/
private def ackQ : ℕ → ℕ → Finset (ℕ × ℕ)
  | 0, j' =>
    ((Finset.range (j' + 2)) ×ˢ (Finset.range (j' + 1))).image (fun p ↦ (p.1, p.1 + p.2 + 2))
  | i' + 1, 0 =>
    liftQueries (2 ^ (i' + 4)) (ackQ i' (2 ^ (i' + 4) - 1))
  | i' + 1, j' + 1 =>
    let s := ackN (i' + 1) j'
    let B := ackN i' (s - 1)
    let qIn := (Finset.range B).biUnion fun r ↦
      (ackQ (i' + 1) j').image (fun e ↦ (r * (s + 1) + e.1, r * (s + 1) + e.2))
    let qCross := liftQueries s (ackQ i' (s - 1))
    qIn ∪ qCross

private theorem ackQ_valid_and_deg :
    ∀ i' j',
      (∀ e ∈ ackQ i' j', e.1 + 2 ≤ e.2 ∧ e.2 ≤ ackN i' j') ∧
      (∀ x, ((ackQ i' j').filter (fun e ↦ e.1 = x)).card ≤ j' + 1) := by
  intro i'
  induction i' with
  | zero =>
    intro j'
    constructor
    · intro e he
      simp only [ackQ, Finset.mem_image, Finset.mem_product, Finset.mem_range] at he
      rcases he with ⟨⟨a, d⟩, ⟨ha, hd⟩, rfl⟩
      simp only [ackN]
      omega
    · intro x
      have hsub : ((ackQ 0 j').filter (fun e ↦ e.1 = x)) ⊆
          (Finset.range (j' + 1)).image (fun d ↦ (x, x + d + 2)) := by
        intro e he
        rcases Finset.mem_filter.mp he with ⟨heQ, hx⟩
        simp only [ackQ, Finset.mem_image, Finset.mem_product, Finset.mem_range] at heQ
        rcases heQ with ⟨⟨a, d⟩, ⟨_, hd⟩, rfl⟩
        dsimp only at hx
        subst hx
        exact Finset.mem_image.mpr ⟨d, Finset.mem_range.mpr hd, rfl⟩
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
  | succ i' ih =>
    intro j'
    induction j' with
    | zero =>
      set s₀ := 2 ^ (i' + 4)
      have hs₀_pos : 1 ≤ s₀ := Nat.one_le_two_pow
      have hprev := ih (s₀ - 1)
      have hdeg_prev : ∀ x, ((ackQ i' (s₀ - 1)).filter (fun e ↦ e.1 = x)).card ≤ s₀ := by
        intro x; have := hprev.2 x; omega
      constructor
      · intro e he
        simp only [ackQ, liftQueries, Finset.mem_image] at he
        rcases he with ⟨p, hp, rfl⟩
        have hvp := hprev.1 p hp
        have hr : rankInFiber (ackQ i' (s₀ - 1)) p.1 p.2 < s₀ := rankInFiber_lt hdeg_prev hp
        simp only [ackN]
        have h1 : p.1 * (s₀ + 1) + rankInFiber (ackQ i' (s₀ - 1)) p.1 p.2 + 2 ≤ p.2 * (s₀ + 1) := by
          have : (p.1 + 2) * (s₀ + 1) ≤ p.2 * (s₀ + 1) := Nat.mul_le_mul_right _ hvp.1
          nlinarith
        have h2 : p.2 * (s₀ + 1) ≤ ackN i' (s₀ - 1) * (s₀ + 1) := Nat.mul_le_mul_right _ hvp.2
        exact ⟨h1, h2⟩
      · intro x
        simpa only [ackQ, Nat.zero_add] using liftQueries_deg_le_one hdeg_prev x
    | succ j' ihj =>
      set s := ackN (i' + 1) j'
      set B := ackN i' (s - 1)
      have hs_ge : 4 ≤ s := ackN_ge_four (i' + 1) j'
      have hprev := ih (s - 1)
      have hdeg_prev : ∀ x, ((ackQ i' (s - 1)).filter (fun e ↦ e.1 = x)).card ≤ s := by
        intro x; have := hprev.2 x; omega
      constructor
      · intro e he
        simp only [ackQ, Finset.mem_union] at he
        rcases he with hIn | hCr
        · simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image] at hIn
          rcases hIn with ⟨r, hr, p, hp, rfl⟩
          have hvp := ihj.1 p hp
          simp only [ackN]
          have h1 : r * (s + 1) + p.2 ≤ (r + 1) * (s + 1) := by nlinarith
          have h2 : (r + 1) * (s + 1) ≤ B * (s + 1) := Nat.mul_le_mul_right _ hr
          exact ⟨by omega, le_trans h1 h2⟩
        · simp only [liftQueries, Finset.mem_image] at hCr
          rcases hCr with ⟨p, hp, rfl⟩
          have hvp := hprev.1 p hp
          have hr := rankInFiber_lt hdeg_prev hp
          simp only [ackN]
          have h1 : p.1 * (s + 1) + rankInFiber (ackQ i' (s - 1)) p.1 p.2 + 2 ≤ p.2 * (s + 1) := by
            have : (p.1 + 2) * (s + 1) ≤ p.2 * (s + 1) := Nat.mul_le_mul_right _ hvp.1
            nlinarith
          exact ⟨h1, Nat.mul_le_mul_right _ hvp.2⟩
      · intro x
        simp only [ackQ, Finset.filter_union]
        have hle_union := Finset.card_union_le
          (((Finset.range B).biUnion fun r ↦
            (ackQ (i' + 1) j').image (fun e ↦ (r * (s + 1) + e.1, r * (s + 1) + e.2))).filter
            (fun e ↦ e.1 = x))
          ((liftQueries s (ackQ i' (s - 1))).filter (fun e ↦ e.1 = x))
        have hcr_le : ((liftQueries s (ackQ i' (s - 1))).filter (fun e ↦ e.1 = x)).card ≤ 1 :=
          liftQueries_deg_le_one hdeg_prev x
        have hin_le : (((Finset.range B).biUnion fun r ↦
            (ackQ (i' + 1) j').image (fun e ↦ (r * (s + 1) + e.1, r * (s + 1) + e.2))).filter
            (fun e ↦ e.1 = x)).card ≤ j' + 1 := by
          let r₀ := x / (s + 1)
          let x₀ := x % (s + 1)
          have hsub : (((Finset.range B).biUnion fun r ↦
              (ackQ (i' + 1) j').image (fun e ↦ (r * (s + 1) + e.1, r * (s + 1) + e.2))).filter
              (fun e ↦ e.1 = x)) ⊆
              ((ackQ (i' + 1) j').filter (fun e ↦ e.1 = x₀)).image
                (fun e ↦ (r₀ * (s + 1) + e.1, r₀ * (s + 1) + e.2)) := by
            intro e he
            rcases Finset.mem_filter.mp he with ⟨heU, hex⟩
            rcases Finset.mem_biUnion.mp heU with ⟨r, _, heI⟩
            rcases Finset.mem_image.mp heI with ⟨p, hp, rfl⟩
            have hvp := ihj.1 p hp
            dsimp only at hex
            have hp1_lt : p.1 < s + 1 := by omega
            have hr_eq : r = r₀ := by
              have hdiv : (r * (s + 1) + p.1) / (s + 1) = r := by
                rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hp1_lt, Nat.add_zero]
              rw [← hdiv, hex]
            have hx_eq : p.1 = x₀ := by
              have hmod : (r * (s + 1) + p.1) % (s + 1) = p.1 := by
                rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hp1_lt]
              rw [← hmod, hex]
            rw [hr_eq]
            exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hx_eq⟩, rfl⟩
          exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (ihj.2 x₀))
        dsimp only [s, B] at hle_union hcr_le hin_le
        omega

private theorem card_ackQ_zero (j' : ℕ) : (ackQ 0 j').card = (j' + 2) * (j' + 1) := by
  simp only [ackQ]
  rw [Finset.card_image_of_injective]
  · simp
  · intro ⟨a₁, d₁⟩ ⟨a₂, d₂⟩ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 (by omega)

private theorem card_ackQ_succ_zero (i' : ℕ) :
    (ackQ (i' + 1) 0).card = (ackQ i' (2 ^ (i' + 4) - 1)).card := by
  have hs₀ : 1 ≤ 2 ^ (i' + 4) := Nat.one_le_two_pow
  have hdeg : ∀ x, ((ackQ i' (2 ^ (i' + 4) - 1)).filter (fun e ↦ e.1 = x)).card ≤ 2 ^ (i' + 4) := by
    intro x; have := (ackQ_valid_and_deg i' (2 ^ (i' + 4) - 1)).2 x; omega
  simp only [ackQ]
  exact card_liftQueries hdeg

private theorem card_ackQ_succ_succ (i' j' : ℕ) :
    let s := ackN (i' + 1) j'
    let B := ackN i' (s - 1)
    (ackQ (i' + 1) (j' + 1)).card = B * (ackQ (i' + 1) j').card + (ackQ i' (s - 1)).card := by
  intro s B
  have hs_ge : 4 ≤ s := ackN_ge_four (i' + 1) j'
  have hdeg : ∀ x, ((ackQ i' (s - 1)).filter (fun e ↦ e.1 = x)).card ≤ s := by
    intro x; have := (ackQ_valid_and_deg i' (s - 1)).2 x; omega
  let qIn := (Finset.range B).biUnion fun r ↦
    (ackQ (i' + 1) j').image (fun e ↦ (r * (s + 1) + e.1, r * (s + 1) + e.2))
  let qCross := liftQueries s (ackQ i' (s - 1))
  have hdisj : Disjoint qIn qCross := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    rcases Finset.mem_biUnion.mp h1 with ⟨r, _, h1I⟩
    rcases Finset.mem_image.mp h1I with ⟨p, hp, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨q, hq, heq⟩
    have hvp := (ackQ_valid_and_deg (i' + 1) j').1 p hp
    have hvq := (ackQ_valid_and_deg i' (s - 1)).1 q hq
    have hrq := rankInFiber_lt hdeg hq
    have hfst : q.1 * (s + 1) + rankInFiber (ackQ i' (s - 1)) q.1 q.2 = r * (s + 1) + p.1 :=
      congrArg Prod.fst heq
    have hsnd : q.2 * (s + 1) = r * (s + 1) + p.2 := congrArg Prod.snd heq
    have hdiv1 : (q.1 * (s + 1) + rankInFiber (ackQ i' (s - 1)) q.1 q.2) / (s + 1) = q.1 := by
      rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
    have hdiv2 : (r * (s + 1) + p.1) / (s + 1) = r := by
      rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
    have hdiv3 : (r * (s + 1) + p.2) / (s + 1) = r := by
      rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
    have hdiv4 : (q.2 * (s + 1)) / (s + 1) = q.2 := Nat.mul_div_cancel q.2 (by omega)
    have hq1 : q.1 = r := by rw [← hdiv1, hfst, hdiv2]
    have hq2 : q.2 = r := by rw [← hdiv4, hsnd, hdiv3]
    omega
  have hqIn_card : qIn.card = B * (ackQ (i' + 1) j').card := by
    rw [Finset.card_biUnion]
    · have hterm : ∀ r ∈ Finset.range B,
          ((ackQ (i' + 1) j').image (fun e ↦ (r * (s + 1) + e.1, r * (s + 1) + e.2))).card =
            (ackQ (i' + 1) j').card := fun r _ ↦
        Finset.card_image_of_injective _ fun e₁ e₂ h ↦ by
          simp only [Prod.mk.injEq] at h; exact Prod.ext (by omega) (by omega)
      rw [Finset.sum_congr rfl hterm, Finset.sum_const_nat (fun _ _ ↦ rfl), Finset.card_range]
    · intro r₁ _ r₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro e h1 h2
      rcases Finset.mem_image.mp h1 with ⟨p₁, hp1, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨p₂, hp2, heq⟩
      have hvp1 := (ackQ_valid_and_deg (i' + 1) j').1 p₁ hp1
      have hvp2 := (ackQ_valid_and_deg (i' + 1) j').1 p₂ hp2
      have hfst : r₂ * (s + 1) + p₂.1 = r₁ * (s + 1) + p₁.1 := congrArg Prod.fst heq
      have hd1 : (r₁ * (s + 1) + p₁.1) / (s + 1) = r₁ := by
        rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
      have hd2 : (r₂ * (s + 1) + p₂.1) / (s + 1) = r₂ := by
        rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
      exact hne (by rw [← hd1, ← hfst, hd2])
  simp only [ackQ]
  change (qIn ∪ qCross).card = B * (ackQ (i' + 1) j').card + (ackQ i' (s - 1)).card
  rw [Finset.card_union_of_disjoint hdisj, hqIn_card, card_liftQueries hdeg]

/-- **Core Circuit Lower Bound**: every interval circuit `E` covering `ackQ i' j'` has size at
least `(i' + 1) * (ackQ i' j').card`. -/
private theorem intervalCircuit_card_ge_ackQ :
    ∀ i' j' (E : Finset (ℕ × ℕ)),
      IsIntervalCircuit (ackN i' j') E → ackQ i' j' ⊆ E →
        (i' + 1) * (ackQ i' j').card ≤ E.card := by
  classical
  intro i'
  induction i' with
  | zero =>
    intro j' E _ hsub
    simpa only [Nat.zero_add, one_mul] using Finset.card_le_card hsub
  | succ i' ih =>
    intro j'
    induction j' with
    | zero =>
      intro E hE hsub
      simp only [ackN] at hE
      set s₀ := 2 ^ (i' + 4)
      set B := ackN i' (s₀ - 1)
      set d := s₀ + 1
      have hs₀ : 1 ≤ s₀ := Nat.one_le_two_pow
      have hprev := ackQ_valid_and_deg i' (s₀ - 1)
      have hdeg : ∀ x, ((ackQ i' (s₀ - 1)).filter (fun e ↦ e.1 = x)).card ≤ s₀ := by
        intro x; have := hprev.2 x; omega
      let E₀ := E.filter (fun e ↦ e.1 / d = e.2 / d)
      let E₁ := E.filter (fun e ↦ e.2 / d = e.1 / d + 1)
      let E₂ := E.filter (fun e ↦ e.1 / d + 2 ≤ e.2 / d)
      let E_bar := E₂.image (fun e ↦ (e.1 / d, e.2 / d))
      have hpart := intervalCircuit_partition_card (d := d) hE
      have hcoarse := intervalCircuit_coarse (B := B) (s := s₀) hE
      have hack_eq : ackQ (i' + 1) 0 = liftQueries s₀ (ackQ i' (s₀ - 1)) := by
        simp only [ackQ, s₀]
      have hsub_bar : ackQ i' (s₀ - 1) ⊆ E_bar := by
        intro p hp
        have hlift_in : (p.1 * d + rankInFiber (ackQ i' (s₀ - 1)) p.1 p.2, p.2 * d) ∈ E := by
          apply hsub; rw [hack_eq]; exact Finset.mem_image.mpr ⟨p, hp, rfl⟩
        have hr := rankInFiber_lt hdeg hp
        have hvp := hprev.1 p hp
        have hd1 : (p.1 * d + rankInFiber (ackQ i' (s₀ - 1)) p.1 p.2) / d = p.1 := by
          rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
        have hd2 : (p.2 * d) / d = p.2 := Nat.mul_div_cancel p.2 (by omega)
        have hmem2 : (p.1 * d + rankInFiber (ackQ i' (s₀ - 1)) p.1 p.2, p.2 * d) ∈ E₂ :=
          Finset.mem_filter.mpr ⟨hlift_in, by dsimp only; omega⟩
        exact Finset.mem_image.mpr ⟨_, hmem2, Prod.ext hd1 hd2⟩
      have hih_bar := ih (s₀ - 1) E_bar hcoarse hsub_bar
      let A := (liftQueries s₀ (ackQ i' (s₀ - 1))).image Prod.fst
      have hA_card : A.card = (ackQ i' (s₀ - 1)).card := card_liftQueries_fst hdeg
      have hsurp := intervalCircuit_surplus (B := B) (s := s₀) hE A
        (fun a ha ↦ by
          rcases Finset.mem_image.mp ha with ⟨e, he, rfl⟩
          rcases Finset.mem_image.mp he with ⟨p, hp, rfl⟩
          have hr := rankInFiber_lt hdeg hp
          dsimp only
          rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          exact hr)
        (fun a ha ↦ by
          rcases Finset.mem_image.mp ha with ⟨e, he, rfl⟩
          rcases Finset.mem_image.mp he with ⟨p, hp, rfl⟩
          have hr := rankInFiber_lt hdeg hp
          have hvp := hprev.1 p hp
          have hd1 : (p.1 * d + rankInFiber (ackQ i' (s₀ - 1)) p.1 p.2) / d = p.1 := by
            rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
          have hd2 : (p.2 * d) / d = p.2 := Nat.mul_div_cancel p.2 (by omega)
          have hmemE : (p.1 * d + rankInFiber (ackQ i' (s₀ - 1)) p.1 p.2, p.2 * d) ∈ E := by
            apply hsub; rw [hack_eq]; exact he
          exact ⟨p.2 * d, Finset.mem_filter.mpr ⟨hmemE, by dsimp only [d] at *; omega⟩⟩)
      have hcard_eq := card_ackQ_succ_zero i'
      dsimp only [E₀, E₁, E₂, E_bar, d, s₀] at hpart hih_bar hA_card hsurp hcard_eq ⊢
      nlinarith
    | succ j' ihj =>
      intro E hE hsub
      simp only [ackN] at hE
      set s := ackN (i' + 1) j'
      set B := ackN i' (s - 1)
      set d := s + 1
      have hs_ge : 4 ≤ s := ackN_ge_four (i' + 1) j'
      have hprev := ackQ_valid_and_deg i' (s - 1)
      have hdeg : ∀ x, ((ackQ i' (s - 1)).filter (fun e ↦ e.1 = x)).card ≤ s := by
        intro x; have := hprev.2 x; omega
      let E₀ := E.filter (fun e ↦ e.1 / d = e.2 / d)
      let E₁ := E.filter (fun e ↦ e.2 / d = e.1 / d + 1)
      let E₂ := E.filter (fun e ↦ e.1 / d + 2 ≤ e.2 / d)
      let E_bar := E₂.image (fun e ↦ (e.1 / d, e.2 / d))
      have hpart := intervalCircuit_partition_card (d := d) hE
      have hblocks_sum := intervalCircuit_block_sum_le (B := B) (s := s) hE
      have hblock_ge : ∀ r ∈ Finset.range B,
          (i' + 2) * (ackQ (i' + 1) j').card ≤
            ((E₀.filter (fun e ↦ e.1 / d = r)).image
              (fun e ↦ (e.1 - r * d, e.2 - r * d))).card := by
        intro r hr
        have hEr := intervalCircuit_restrict_block (m := B * d) (s := s) hE r
        apply ihj _ hEr
        intro p hp
        have hvp := (ackQ_valid_and_deg (i' + 1) j').1 p hp
        have hmemE : (r * d + p.1, r * d + p.2) ∈ E := by
          apply hsub
          simp only [ackQ, Finset.mem_union]
          exact Or.inl (Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_image.mpr ⟨p, hp, rfl⟩⟩)
        have hd1 : (r * d + p.1) / d = r := by
          rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
        have hd2 : (r * d + p.2) / d = r := by
          rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
        have hmem0 : (r * d + p.1, r * d + p.2) ∈ E₀.filter (fun e ↦ e.1 / d = r) :=
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hmemE, by dsimp only; omega⟩, hd1⟩
        exact Finset.mem_image.mpr ⟨_, hmem0,
          Prod.ext (Nat.add_sub_cancel_left _ _) (Nat.add_sub_cancel_left _ _)⟩
      have hE0_ge : (i' + 2) * (B * (ackQ (i' + 1) j').card) ≤ E₀.card := by
        have h1 := Finset.sum_le_sum hblock_ge
        rw [Finset.sum_const_nat (fun _ _ ↦ rfl), Finset.card_range] at h1
        have h2 : (i' + 2) * (B * (ackQ (i' + 1) j').card) =
            B * ((i' + 2) * (ackQ (i' + 1) j').card) := by ring
        dsimp only [E₀, d] at h1 hblocks_sum ⊢
        omega
      have hcoarse := intervalCircuit_coarse (B := B) (s := s) hE
      have hsub_bar : ackQ i' (s - 1) ⊆ E_bar := by
        intro p hp
        have hlift_in : (p.1 * d + rankInFiber (ackQ i' (s - 1)) p.1 p.2, p.2 * d) ∈ E := by
          apply hsub
          simp only [ackQ, Finset.mem_union]
          exact Or.inr (Finset.mem_image.mpr ⟨p, hp, rfl⟩)
        have hr := rankInFiber_lt hdeg hp
        have hvp := hprev.1 p hp
        have hd1 : (p.1 * d + rankInFiber (ackQ i' (s - 1)) p.1 p.2) / d = p.1 := by
          rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
        have hd2 : (p.2 * d) / d = p.2 := Nat.mul_div_cancel p.2 (by omega)
        exact Finset.mem_image.mpr
          ⟨_, Finset.mem_filter.mpr ⟨hlift_in, by dsimp only; omega⟩, Prod.ext hd1 hd2⟩
      have hih_bar := ih (s - 1) E_bar hcoarse hsub_bar
      let qCross := liftQueries s (ackQ i' (s - 1))
      let A := qCross.image Prod.fst
      have hA_card : A.card = (ackQ i' (s - 1)).card := card_liftQueries_fst hdeg
      have hsurp := intervalCircuit_surplus (B := B) (s := s) hE A
        (fun a ha ↦ by
          rcases Finset.mem_image.mp ha with ⟨e, he, rfl⟩
          rcases Finset.mem_image.mp he with ⟨p, hp, rfl⟩
          have hr := rankInFiber_lt hdeg hp
          dsimp only
          rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          exact hr)
        (fun a ha ↦ by
          rcases Finset.mem_image.mp ha with ⟨e, he, rfl⟩
          rcases Finset.mem_image.mp he with ⟨p, hp, rfl⟩
          have hr := rankInFiber_lt hdeg hp
          have hvp := hprev.1 p hp
          have hd1 : (p.1 * d + rankInFiber (ackQ i' (s - 1)) p.1 p.2) / d = p.1 := by
            rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
          have hd2 : (p.2 * d) / d = p.2 := Nat.mul_div_cancel p.2 (by omega)
          have hmemE : (p.1 * d + rankInFiber (ackQ i' (s - 1)) p.1 p.2, p.2 * d) ∈ E := by
            apply hsub; simp only [ackQ, Finset.mem_union]; exact Or.inr he
          exact ⟨p.2 * d, Finset.mem_filter.mpr ⟨hmemE, by dsimp only [d] at *; omega⟩⟩)
      have hcard_eq := card_ackQ_succ_succ i' j'
      dsimp only [E₀, E₁, E₂, E_bar, d, B, s] at hpart hE0_ge hih_bar hA_card hsurp hcard_eq ⊢
      nlinarith

/-! ## Pure-`ℕ` Query Density Bound and Ackermann Growth Upper Bound -/

private theorem ackN_ge_two_mul_add_two : ∀ i' j', 2 * j' + 4 ≤ ackN i' j' := by
  intro i'
  induction i' with
  | zero => intro j'; simp only [ackN]; omega
  | succ i' ih =>
    intro j'
    induction j' with
    | zero =>
      simp only [ackN]
      have h1 := ih (2 ^ (i' + 4) - 1)
      have h2 : 16 ≤ 2 ^ (i' + 4) := by
        have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (show 4 ≤ i' + 4 by omega); omega
      nlinarith
    | succ j' ihj =>
      simp only [ackN]
      have h1 := ih (ackN (i' + 1) j' - 1)
      nlinarith

private theorem ackN_succ_ge_pow : ∀ i' j', 2 ^ (i' + j' + 5) ≤ ackN (i' + 1) j' := by
  intro i' j'
  induction j' with
  | zero =>
    simp only [ackN]
    have h1 := ackN_ge_two_mul_add_two i' (2 ^ (i' + 4) - 1)
    have h2 : 1 ≤ 2 ^ (i' + 4) := Nat.one_le_two_pow
    have h3 : 2 ^ (i' + 5) = 2 * 2 ^ (i' + 4) := by rw [pow_succ']
    have h4 : 2 ^ (i' + 5) ≤ ackN i' (2 ^ (i' + 4) - 1) := by omega
    nlinarith
  | succ j' ih =>
    simp only [ackN]
    have h1 := ackN_ge_two_mul_add_two i' (ackN (i' + 1) j' - 1)
    have h2 : 2 ^ (i' + (j' + 1) + 5) = 2 * 2 ^ (i' + j' + 5) := by
      rw [show i' + (j' + 1) + 5 = (i' + j' + 5) + 1 by omega, pow_succ']
    nlinarith

private theorem ackQ_density :
    ∀ i' j',
      (2 ^ (i' + j' + 2) + 2 ^ (j' + 1) + 1) * (j' + 1) * ackN i' j' ≤
        2 ^ (i' + j' + 4) * (ackQ i' j').card := by
  intro i'
  induction i' with
  | zero =>
    intro j'
    rw [card_ackQ_zero]
    simp only [ackN, Nat.zero_add]
    have hp1 : 2 ^ (j' + 2) = 2 * 2 ^ (j' + 1) := by rw [pow_succ']
    have hp2 : 2 ^ (j' + 4) = 8 * 2 ^ (j' + 1) := by
      rw [show j' + 4 = (j' + 1) + 3 by omega, pow_add]; ring
    have hpos : 1 ≤ 2 ^ (j' + 1) := Nat.one_le_two_pow
    rw [hp1, hp2]
    have hcoeff : (2 * 2 ^ (j' + 1) + 2 ^ (j' + 1) + 1) * 2 ≤ 8 * 2 ^ (j' + 1) := by omega
    have hmul := Nat.mul_le_mul_right ((j' + 2) * (j' + 1)) hcoeff
    linarith
  | succ i' ih =>
    intro j'
    induction j' with
    | zero =>
      rw [card_ackQ_succ_zero]
      simp only [ackN, Nat.add_zero, Nat.zero_add, mul_one]
      set s₀ := 2 ^ (i' + 4)
      set B := ackN i' (s₀ - 1)
      have hs₀_ge : 16 ≤ s₀ := by
        have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (show 4 ≤ i' + 4 by omega); omega
      have hih := ih (s₀ - 1)
      have hpow_lhs : 2 ^ (i' + (s₀ - 1) + 4) = 2 ^ (i' + 5) * 2 ^ (s₀ - 2) := by
        rw [← pow_add]; congr 1; omega
      have hpow_rhs1 : 2 ^ (i' + (s₀ - 1) + 2) = 2 ^ (i' + 3) * 2 ^ (s₀ - 2) := by
        rw [← pow_add]; congr 1; omega
      have hpow_rhs2 : 2 ^ ((s₀ - 1) + 1) = 4 * 2 ^ (s₀ - 2) := by
        rw [show (s₀ - 1) + 1 = 2 + (s₀ - 2) by omega, pow_add]; norm_num
      have h2pos : 0 < 2 ^ (s₀ - 2) := Nat.two_pow_pos _
      rw [hpow_lhs, hpow_rhs1, hpow_rhs2, show (s₀ - 1) + 1 = s₀ by omega] at hih
      have hstep1 : (2 ^ (i' + 3) + 4) * s₀ * B * 2 ^ (s₀ - 2) ≤
          (2 ^ (i' + 5) * (ackQ i' (s₀ - 1)).card) * 2 ^ (s₀ - 2) := by nlinarith
      have hcancel : (2 ^ (i' + 3) + 4) * s₀ * B ≤ 2 ^ (i' + 5) * (ackQ i' (s₀ - 1)).card :=
        Nat.le_of_mul_le_mul_right hstep1 h2pos
      have hs₀_eq : s₀ = 2 * 2 ^ (i' + 3) := by
        simp only [s₀, pow_succ']
      have hpow8 : 8 ≤ 2 ^ (i' + 3) := by
        have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (show 3 ≤ i' + 3 by omega); omega
      have hcomp : (2 ^ (i' + 3) + 2 + 1) * (s₀ + 1) ≤ (2 ^ (i' + 3) + 4) * s₀ := by nlinarith
      have hB : (2 ^ (i' + 3) + 2 + 1) * (B * (s₀ + 1)) ≤ (2 ^ (i' + 3) + 4) * s₀ * B := by
        calc (2 ^ (i' + 3) + 2 + 1) * (B * (s₀ + 1))
            = (2 ^ (i' + 3) + 2 + 1) * (s₀ + 1) * B := by ring
          _ ≤ (2 ^ (i' + 3) + 4) * s₀ * B := Nat.mul_le_mul_right B hcomp
      have h2eq : i' + 1 + 2 = i' + 3 := by omega
      have h5eq : i' + 1 + 4 = i' + 5 := by omega
      rw [h2eq, h5eq]
      exact le_trans hB hcancel
    | succ j' ihj =>
      set s := ackN (i' + 1) j'
      set B := ackN i' (s - 1)
      have hs_pow : 2 ^ (i' + j' + 5) ≤ s := ackN_succ_ge_pow i' j'
      have hs_ge : j' + 5 ≤ s := by
        have hlt : i' + j' + 5 < 2 ^ (i' + j' + 5) := Nat.lt_two_pow_self
        omega
      have hcard := card_ackQ_succ_succ i' j'
      dsimp only at hcard
      rw [hcard]
      simp only [ackN]
      have hIn : (2 ^ (i' + j' + 4) + 2 ^ (j' + 2) + 2) * (j' + 1) * B * s ≤
          2 ^ (i' + j' + 6) * (B * (ackQ (i' + 1) j').card) := by
        have h1 : 2 ^ (i' + j' + 4) = 2 * 2 ^ (i' + 1 + j' + 2) := by
          rw [show i' + j' + 4 = (i' + 1 + j' + 2) + 1 by omega, pow_succ']
        have h2 : 2 ^ (j' + 2) = 2 * 2 ^ (j' + 1) := by rw [pow_succ']
        have h3 : 2 ^ (i' + j' + 6) = 2 * 2 ^ (i' + 1 + j' + 4) := by
          rw [show i' + j' + 6 = (i' + 1 + j' + 4) + 1 by omega, pow_succ']
        rw [h1, h2, h3]
        have hmul := Nat.mul_le_mul_left (2 * B) ihj
        linarith
      have hCr : (2 ^ (i' + j' + 4) + 2 * 2 ^ (j' + 2)) * B * s ≤
          2 ^ (i' + j' + 6) * (ackQ i' (s - 1)).card := by
        have hih := ih (s - 1)
        have h2pos : 0 < 2 ^ (s - j' - 3) := Nat.two_pow_pos _
        have hp_l : 2 ^ (i' + (s - 1) + 4) = 2 ^ (i' + j' + 6) * 2 ^ (s - j' - 3) := by
          rw [← pow_add]; congr 1; omega
        have hp_r1 : 2 ^ (i' + (s - 1) + 2) = 2 ^ (i' + j' + 4) * 2 ^ (s - j' - 3) := by
          rw [← pow_add]; congr 1; omega
        have hp_r2 : 2 ^ ((s - 1) + 1) = (2 * 2 ^ (j' + 2)) * 2 ^ (s - j' - 3) := by
          have : (2 * 2 ^ (j' + 2)) * 2 ^ (s - j' - 3) = 2 ^ (j' + 3) * 2 ^ (s - j' - 3) := by
            rw [← pow_succ']
          rw [this, ← pow_add]; congr 1; omega
        rw [hp_l, hp_r1, hp_r2, show (s - 1) + 1 = s by omega] at hih
        have hstep : ((2 ^ (i' + j' + 4) + 2 * 2 ^ (j' + 2)) * B * s) * 2 ^ (s - j' - 3) ≤
            (2 ^ (i' + j' + 6) * (ackQ i' (s - 1)).card) * 2 ^ (s - j' - 3) := by nlinarith
        exact Nat.le_of_mul_le_mul_right hstep h2pos
      have hj_le_pow : j' + 2 ≤ 2 ^ (j' + 2) := le_of_lt Nat.lt_two_pow_self
      have hpow_c : 4 * 2 ^ (j' + 2) ≤ 2 ^ (i' + j' + 4) := by
        have h1 : 4 * 2 ^ (j' + 2) = 2 ^ (j' + 4) := by
          rw [show j' + 4 = (j' + 2) + 2 by omega, pow_add]; ring
        rw [h1]
        exact Nat.pow_le_pow_right (by omega) (by omega)
      have hs_big : 2 * 2 ^ (i' + j' + 4) ≤ s := by
        rw [← pow_succ']
        exact hs_pow
      have hgap : (2 ^ (i' + j' + 4) + 2 ^ (j' + 2) + 1) * (j' + 2) ≤
          (2 ^ (j' + 2) + j') * s := by
        have hpos1 : 1 ≤ 2 ^ (j' + 2) := Nat.one_le_two_pow
        have h1 : 2 ^ (i' + j' + 4) + 2 ^ (j' + 2) + 1 ≤ 2 * 2 ^ (i' + j' + 4) := by omega
        have h2 : (2 ^ (i' + j' + 4) + 2 ^ (j' + 2) + 1) * (j' + 2) ≤
            (2 * 2 ^ (i' + j' + 4)) * 2 ^ (j' + 2) := Nat.mul_le_mul h1 hj_le_pow
        have h3 : (2 * 2 ^ (i' + j' + 4)) * 2 ^ (j' + 2) ≤ s * 2 ^ (j' + 2) :=
          Nat.mul_le_mul_right _ hs_big
        nlinarith
      have h4eq : i' + 1 + (j' + 1) + 2 = i' + j' + 4 := by omega
      have h6eq : i' + 1 + (j' + 1) + 4 = i' + j' + 6 := by omega
      rw [h4eq, h6eq, Nat.mul_add]
      nlinarith

private theorem four_mul_card_ackQ_ge (i' : ℕ) :
    ackN i' 0 ≤ 4 * (ackQ i' 0).card := by
  have hd := ackQ_density i' 0
  simp only [Nat.add_zero, Nat.zero_add, mul_one, pow_one] at hd
  have h1 : 2 ^ (i' + 4) = 4 * 2 ^ (i' + 2) := by
    rw [show i' + 4 = 2 + (i' + 2) by omega, pow_add]; norm_num
  rw [h1] at hd
  have h2 : 2 ^ (i' + 2) * ackN i' 0 ≤ 2 ^ (i' + 2) * (4 * (ackQ i' 0).card) := by nlinarith
  exact Nat.le_of_mul_le_mul_left h2 (Nat.two_pow_pos _)

private theorem card_ackQ_zero_le_ackN (i' : ℕ) : (ackQ i' 0).card ≤ ackN i' 0 := by
  have hval := ackQ_valid_and_deg i' 0
  have hsub : (ackQ i' 0).image Prod.fst ⊆ Finset.range (ackN i' 0) := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨e, he, rfl⟩
    have := hval.1 e he
    exact Finset.mem_range.mpr (by omega)
  have hinj : Set.InjOn Prod.fst (ackQ i' 0 : Set (ℕ × ℕ)) := by
    intro e₁ h1 e₂ h2 hfst
    have hcard := hval.2 e₁.1
    rw [Finset.card_le_one] at hcard
    exact hcard e₁ (Finset.mem_filter.mpr ⟨h1, rfl⟩) e₂ (Finset.mem_filter.mpr ⟨h2, hfst.symm⟩)
  rw [← Finset.card_image_of_injOn hinj]
  exact (Finset.card_le_card hsub).trans (by simp)

private theorem ackermann_two_ge_sq_succ (x : ℕ) (hx : 1 ≤ x) :
    (x + 1) ^ 2 ≤ Nat.ackermann 2 x := by
  rw [Nat.ackermann_two]
  have hpow : x + 2 ≤ 2 ^ (x + 1) := by
    induction x with
    | zero => omega
    | succ k ih =>
      by_cases hk : k = 0
      · subst hk; norm_num
      · have h1 := ih (by omega)
        rw [show k + 1 + 1 = (k + 1) + 1 by omega, pow_succ']
        omega
  have hmul : (x + 2) * (x + 1) ≤ 2 ^ (x + 1) * (x + 1) := Nat.mul_le_mul_right _ hpow
  have hsq : (x + 1) ^ 2 + 1 ≤ (x + 2) * (x + 1) := by nlinarith
  omega

private theorem ackermann_mul_succ_le {k y : ℕ} (hk : 2 ≤ k) (hy : 1 ≤ y) :
    Nat.ackermann k y * (y + 1) ≤ Nat.ackermann (k + 1) y := by
  have hge2 : Nat.ackermann 2 (Nat.ackermann k y) ≤ Nat.ackermann k (Nat.ackermann k y) :=
    Nat.ackermann_monotone_left _ hk
  have hlt : y < Nat.ackermann k y := Nat.lt_ackermann k y
  have hsq := ackermann_two_ge_sq_succ (Nat.ackermann k y) (by omega)
  have hstep1 : Nat.ackermann k y * (y + 1) ≤ Nat.ackermann k (Nat.ackermann k y) := by
    nlinarith
  have hiter : Nat.ackermann k (Nat.ackermann k y) = (Nat.ackermann k)^[2] y := rfl
  have hmono_iter : ∀ n m, n ≤ m → (Nat.ackermann k)^[n] y ≤ (Nat.ackermann k)^[m] y := by
    intro n m hnm
    induction hnm with
    | refl => exact le_rfl
    | @step m _ ih =>
      rw [Function.iterate_succ_apply']
      exact le_trans ih (le_of_lt (Nat.lt_ackermann k _))
  rw [Nat.ackermann_succ]
  exact le_trans hstep1 (by rw [hiter]; exact hmono_iter 2 (y + 1) (by omega))

private theorem two_pow_le_ackermann_one (i' : ℕ) :
    2 ^ (i' + 4) ≤ Nat.ackermann (2 * i' + 4) 1 := by
  induction i' with
  | zero =>
    have h1 := Nat.ackermann_three_one
    have h2 : Nat.ackermann 3 1 ≤ Nat.ackermann 4 1 := Nat.ackermann_le_succ_left 3 1
    simp only [Nat.mul_zero, Nat.zero_add]
    omega
  | succ i' ih =>
    have h1 : 2 ^ (i' + 1 + 4) = 2 * 2 ^ (i' + 4) := by
      rw [show i' + 1 + 4 = (i' + 4) + 1 by omega, pow_succ']
    have h2 : Nat.ackermann (2 * i' + 4) 1 * 2 ≤ Nat.ackermann (2 * i' + 5) 1 := by
      simpa only [show 1 + 1 = 2 by rfl] using ackermann_mul_succ_le (k := 2 * i' + 4) (y := 1)
        (by omega) le_rfl
    have h3 : Nat.ackermann (2 * i' + 5) 1 ≤ Nat.ackermann (2 * (i' + 1) + 4) 1 :=
      Nat.ackermann_monotone_left 1 (by omega)
    omega

private theorem ackN_le_ackermann : ∀ i' j', ackN i' j' ≤ Nat.ackermann (2 * i' + 3) (j' + 1) := by
  intro i'
  induction i' with
  | zero =>
    intro j'
    simp only [ackN]
    have h1 := ackermann_two_ge_sq_succ (j' + 1) (by omega)
    have h2 : Nat.ackermann 2 (j' + 1) ≤ Nat.ackermann 3 (j' + 1) :=
      Nat.ackermann_le_succ_left 2 (j' + 1)
    nlinarith
  | succ i' ih =>
    set k := 2 * i' + 3
    have hf : ∀ y, 1 ≤ y → ackN i' (y - 1) * (y + 1) ≤ Nat.ackermann (k + 1) y := by
      intro y hy
      have h1 : ackN i' (y - 1) ≤ Nat.ackermann k y := by
        simpa only [show y - 1 + 1 = y by omega] using ih (y - 1)
      have h2 := Nat.mul_le_mul_right (y + 1) h1
      exact le_trans h2 (ackermann_mul_succ_le (by omega) hy)
    have hiter : ∀ j', ackN (i' + 1) j' ≤ (Nat.ackermann (k + 1))^[j' + 2] 1 := by
      intro j'
      induction j' with
      | zero =>
        simp only [ackN]
        have hs0 : 1 ≤ 2 ^ (i' + 4) := Nat.one_le_two_pow
        have h1 := hf (2 ^ (i' + 4)) hs0
        have h2 := two_pow_le_ackermann_one i'
        have h3 : Nat.ackermann (k + 1) (2 ^ (i' + 4)) ≤
            Nat.ackermann (k + 1) (Nat.ackermann (k + 1) 1) :=
          Nat.ackermann_monotone_right (k + 1) (by simpa only [k] using h2)
        exact le_trans h1 h3
      | succ j' ihj =>
        simp only [ackN]
        have hs : 1 ≤ ackN (i' + 1) j' := by have := ackN_ge_four (i' + 1) j'; omega
        have h1 := hf (ackN (i' + 1) j') hs
        have h2 := Nat.ackermann_monotone_right (k + 1) ihj
        rw [show j' + 1 + 2 = (j' + 2) + 1 by omega, Function.iterate_succ_apply']
        exact le_trans h1 h2
    intro j'
    have h1 := hiter j'
    have hmono : ∀ n a b, a ≤ b →
        (Nat.ackermann (k + 1))^[n] a ≤ (Nat.ackermann (k + 1))^[n] b := by
      intro n
      induction n with
      | zero => intro _ _ hab; exact hab
      | succ n ihn =>
        intro a b hab
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact Nat.ackermann_monotone_right (k + 1) (ihn a b hab)
    have h2 := hmono (j' + 2) 1 (j' + 1) (by omega)
    rw [show 2 * (i' + 1) + 3 = (k + 1) + 1 by omega, Nat.ackermann_succ]
    exact le_trans h1 h2

/-! ## Tiling to Arbitrary `m ≥ 578`, `lem:ORSP_lowerbound`, and `thm:LZSE_grammar_differ` -/

private theorem ackN_one_zero_eq : ackN 1 0 = 578 := by
  simp only [ackN]
  norm_num

private theorem ackN_strictMono_left (i' : ℕ) : ackN i' 0 < ackN (i' + 1) 0 := by
  simp only [ackN]
  have hmono_j : ∀ a b c, b ≤ c → ackN a b ≤ ackN a c := by
    intro a
    induction a with
    | zero => intro b c hbc; simp only [ackN]; omega
    | succ a iha =>
      intro b c hbc
      induction hbc with
      | refl => exact le_rfl
      | @step c hbc ihc =>
        have hge := ackN_ge_four (a + 1) c
        have hstep : ackN (a + 1) c ≤ ackN (a + 1) (c + 1) := by
          simp only [ackN]
          have hB := ackN_ge_four a (ackN (a + 1) c - 1)
          nlinarith
        exact le_trans ihc hstep
  have hle := hmono_j i' 0 (2 ^ (i' + 4) - 1) (Nat.zero_le _)
  have hpos := ackN_ge_four i' (2 ^ (i' + 4) - 1)
  have h2 : 16 ≤ 2 ^ (i' + 4) := by
    have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (show 4 ≤ i' + 4 by omega); omega
  nlinarith

/-- **Theorem `lem:ORSP_lowerbound` (Chazelle–Rosenberg 1991, `main.tex:289-291`)**: for every
`m ≥ 578`, there exists an `ORSPInstance m` whose optimal semigroup circuit uses at least
`m * Nat.inverseAckermann m / 32` binary semigroup operations. -/
theorem orsp_lower_bound (m : ℕ) (hm : 578 ≤ m) :
    ∃ Q : ORSPInstance m, m * Nat.inverseAckermann m ≤ 32 * minSemigroupOps Q := by
  classical
  have hex : ∃ t, m < ackN t 0 := by
    have hge : ∀ t, t ≤ ackN t 0 := by
      intro t
      induction t with
      | zero => simp [ackN]
      | succ t ih => have := ackN_strictMono_left t; omega
    exact ⟨m + 1, by have := hge (m + 1); omega⟩
  let nextI := Nat.find hex
  have hnext_gt : m < ackN nextI 0 := Nat.find_spec hex
  have hnext_ge2 : 2 ≤ nextI := by
    by_contra hlt
    have hle1 : nextI ≤ 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
    · rw [h0] at hnext_gt; simp [ackN] at hnext_gt; omega
    · rw [h1, ackN_one_zero_eq] at hnext_gt; omega
  let i' := nextI - 1
  have hi'_ge1 : 1 ≤ i' := by omega
  have hN_le : ackN i' 0 ≤ m := by
    have hlt : i' < nextI := by omega
    exact Nat.le_of_not_lt (Nat.find_min hex hlt)
  have hm_lt_next : m < ackN (i' + 1) 0 := by
    simpa only [show i' + 1 = nextI by omega] using hnext_gt
  have hinv_le : Nat.inverseAckermann m ≤ 4 * (i' + 1) := by
    have h1 : m < Nat.ackermann (2 * i' + 5) 1 :=
      lt_of_lt_of_le hm_lt_next (ackN_le_ackermann (i' + 1) 0)
    have hlog_lt : Nat.log 2 m < m := Nat.log_lt_self 2 (by omega)
    have h2 : Nat.log 2 m + 1 < Nat.ackermann (2 * i' + 5) 1 := by omega
    have h3 : Nat.inverseAckermann m ≤ 2 * i' + 5 :=
      (Nat.inverseAckermann_le_iff (by omega)).mpr h2
    omega
  set N := ackN i' 0
  have hN_ge : 4 ≤ N := ackN_ge_four i' 0
  let q := m / N
  have hq_ge : 1 ≤ q := Nat.div_pos hN_le (by omega)
  let tiled : Finset (ℕ × ℕ) :=
    (Finset.range q).biUnion fun t ↦
      (ackQ i' 0).image (fun e ↦ (t * N + e.1, t * N + e.2))
  have htiled_valid : ∀ e ∈ tiled, e.1 + 2 ≤ e.2 ∧ e.2 ≤ m := by
    intro e he
    rcases Finset.mem_biUnion.mp he with ⟨t, ht, heI⟩
    rcases Finset.mem_image.mp heI with ⟨p, hp, rfl⟩
    have hvp := (ackQ_valid_and_deg i' 0).1 p hp
    have htq : t < q := Finset.mem_range.mp ht
    have hqN : q * N ≤ m := Nat.div_mul_le_self m N
    have h1 : t * N + p.2 ≤ (t + 1) * N := by nlinarith
    have h2 : (t + 1) * N ≤ q * N := Nat.mul_le_mul_right N htq
    exact ⟨by omega, by omega⟩
  have htiled_card_le : tiled.card ≤ m := by
    have h1 : tiled.card ≤ ∑ t ∈ Finset.range q,
        ((ackQ i' 0).image (fun e ↦ (t * N + e.1, t * N + e.2))).card :=
      Finset.card_biUnion_le
    have h2 : ∀ t ∈ Finset.range q,
        ((ackQ i' 0).image (fun e ↦ (t * N + e.1, t * N + e.2))).card ≤ N := fun t _ ↦
      Finset.card_image_le.trans (card_ackQ_zero_le_ackN i')
    have h3 := le_trans h1 (Finset.sum_le_sum h2)
    rw [Finset.sum_const_nat (fun _ _ ↦ rfl), Finset.card_range] at h3
    exact le_trans h3 (Nat.div_mul_le_self m N)
  let qList : List (ℕ × ℕ) := tiled.toList
  have hqList_len : qList.length ≤ m := by
    simpa only [qList, Finset.length_toList] using htiled_card_le
  let Q : ORSPInstance m :=
    { queries := fun idx ↦
        if h : idx.1 < qList.length then ((qList[idx.1]'h).1, (qList[idx.1]'h).2 - 1) else (0, 0)
      valid := by
        intro idx
        by_cases h : idx.1 < qList.length
        · simp only [h, ↓reduceDIte]
          have hmem : qList[idx.1]'h ∈ tiled :=
            (Finset.mem_toList).mp (List.getElem_mem h)
          have hv := htiled_valid _ hmem
          omega
        · simp only [h, ↓reduceDIte]; omega }
  refine ⟨Q, ?_⟩
  rcases exists_minSemigroupOps Q with ⟨C, hCsol, hCnum⟩
  rcases circuit_to_intervalCircuit C hCsol with ⟨E, hE, hEcard, hEcov⟩
  have htiled_sub_E : tiled ⊆ E := by
    intro e he
    have hmemL : e ∈ qList := Finset.mem_toList.mpr he
    rw [List.mem_iff_getElem] at hmemL
    rcases hmemL with ⟨idx, hidx, heq⟩
    have hv := htiled_valid e he
    let finIdx : Fin m := ⟨idx, lt_of_lt_of_le hidx hqList_len⟩
    have hq_idx : Q.queries finIdx = (e.1, e.2 - 1) := by
      simp only [Q, finIdx, hidx, ↓reduceDIte, heq]
    have hcov := hEcov finIdx (by rw [hq_idx]; dsimp only; omega)
    rw [hq_idx] at hcov
    simpa only [show e.2 - 1 + 1 = e.2 by omega] using hcov
  let blockE : ℕ → Finset (ℕ × ℕ) := fun t ↦
    E.filter (fun e ↦ t * N ≤ e.1 ∧ e.2 ≤ (t + 1) * N)
  have hdisj : ∀ t₁ ∈ Finset.range q, ∀ t₂ ∈ Finset.range q, t₁ ≠ t₂ →
      Disjoint (blockE t₁) (blockE t₂) := by
    intro t₁ _ t₂ _ hne
    rw [Finset.disjoint_left]
    intro e h1 h2
    rcases Finset.mem_filter.mp h1 with ⟨heE, h1a, h1b⟩
    rcases Finset.mem_filter.mp h2 with ⟨_, h2a, h2b⟩
    have hab := (hE e heE).1
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (t₁ + 1) * N ≤ t₂ * N := Nat.mul_le_mul_right N hlt
      omega
    · have : (t₂ + 1) * N ≤ t₁ * N := Nat.mul_le_mul_right N hgt
      omega
  have hsum_le_E : ∑ t ∈ Finset.range q, (blockE t).card ≤ E.card := by
    rw [← Finset.card_biUnion (fun t₁ h1 t₂ h2 hne ↦ hdisj t₁ h1 t₂ h2 hne)]
    apply Finset.card_le_card
    intro e he
    rcases Finset.mem_biUnion.mp he with ⟨_, _, hmem⟩
    exact (Finset.mem_filter.mp hmem).1
  have hblock_lb : ∀ t ∈ Finset.range q, (i' + 1) * (ackQ i' 0).card ≤ (blockE t).card := by
    intro t ht
    let Et := (blockE t).image (fun e ↦ (e.1 - t * N, e.2 - t * N))
    have hEt_circ : IsIntervalCircuit N Et := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨⟨a, b⟩, hab, rfl⟩
      rcases Finset.mem_filter.mp hab with ⟨habE, ha_ge, hb_le⟩
      rcases hE (a, b) habE with ⟨hab2, _, c₁, c₂, hac2, hc21, hc1b, hL, hR⟩
      dsimp only at hab2 hac2 hc1b hL hR ha_ge hb_le
      have hb_le' : b ≤ t * N + N := by linarith
      refine ⟨by omega, by dsimp only; omega, c₁ - t * N, c₂ - t * N, by omega, by omega,
        by omega, ?_, ?_⟩
      · rcases hL with h1 | hmem
        · exact Or.inl (by omega)
        · right
          exact Finset.mem_image.mpr ⟨(a, c₁),
            Finset.mem_filter.mpr ⟨hmem, ha_ge, by omega⟩, rfl⟩
      · rcases hR with h1 | hmem
        · exact Or.inl (by omega)
        · right
          exact Finset.mem_image.mpr ⟨(c₂, b),
            Finset.mem_filter.mpr ⟨hmem, by omega, hb_le⟩, rfl⟩
    have hEt_sub : ackQ i' 0 ⊆ Et := by
      intro p hp
      have hvp := (ackQ_valid_and_deg i' 0).1 p hp
      have hmemT : (t * N + p.1, t * N + p.2) ∈ tiled :=
        Finset.mem_biUnion.mpr ⟨t, ht, Finset.mem_image.mpr ⟨p, hp, rfl⟩⟩
      have hmemB : (t * N + p.1, t * N + p.2) ∈ blockE t :=
        Finset.mem_filter.mpr ⟨htiled_sub_E hmemT, Nat.le_add_right _ _, by nlinarith⟩
      exact Finset.mem_image.mpr ⟨_, hmemB,
        Prod.ext (Nat.add_sub_cancel_left _ _) (Nat.add_sub_cancel_left _ _)⟩
    exact le_trans (intervalCircuit_card_ge_ackQ i' 0 Et hEt_circ hEt_sub) Finset.card_image_le
  have hE_lb : q * ((i' + 1) * (ackQ i' 0).card) ≤ E.card := by
    have h1 := Finset.sum_le_sum hblock_lb
    rw [Finset.sum_const_nat (fun _ _ ↦ rfl), Finset.card_range] at h1
    exact le_trans h1 hsum_le_E
  have hdens : N ≤ 4 * (ackQ i' 0).card := four_mul_card_ackQ_ge i'
  have hm_lt_2qN : m ≤ 2 * q * N := by
    have hdiv : N * q + m % N = m := Nat.div_add_mod m N
    have hmod : m % N < N := Nat.mod_lt m (by omega)
    nlinarith
  have hstep1 : m * Nat.inverseAckermann m ≤ (2 * q * N) * (4 * (i' + 1)) :=
    Nat.mul_le_mul hm_lt_2qN hinv_le
  have hstep2 : (2 * q * N) * (4 * (i' + 1)) = 8 * q * (i' + 1) * N := by ring
  have hstep3 : 8 * q * (i' + 1) * N ≤ 8 * q * (i' + 1) * (4 * (ackQ i' 0).card) :=
    Nat.mul_le_mul_left _ hdens
  have hstep4 : 8 * q * (i' + 1) * (4 * (ackQ i' 0).card) =
      32 * (q * ((i' + 1) * (ackQ i' 0).card)) := by ring
  omega

private theorem inverseAckermann_three_mul_add_one_le (m : ℕ) (hm : 1 ≤ m) :
    Nat.inverseAckermann (3 * m + 1) ≤ 2 * Nat.inverseAckermann m := by
  set k := Nat.inverseAckermann m
  have hk_ge : 1 ≤ k := Nat.one_le_inverseAckermann m
  have hlog_m : Nat.log 2 m + 1 < Nat.ackermann k 1 :=
    Nat.log_add_one_lt_ackermann_inverseAckermann m
  have hlog_3m : Nat.log 2 (3 * m + 1) ≤ Nat.log 2 m + 2 := by
    have hle : 3 * m + 1 ≤ 4 * m := by omega
    have h1 : Nat.log 2 (3 * m + 1) ≤ Nat.log 2 (4 * m) := Nat.log_mono_right hle
    have h2 : Nat.log 2 (4 * m) = Nat.log 2 m + 2 := by
      rw [show 4 * m = (m * 2) * 2 by omega,
        Nat.log_mul_base (by omega) (by omega),
        Nat.log_mul_base (by omega) (by omega)]
    omega
  have hack_grow : Nat.ackermann k 1 + 2 ≤ Nat.ackermann (k + 1) 1 := by
    have h2 : Nat.ackermann 1 1 = 3 := by rw [Nat.ackermann_one]
    have h3 : 3 ≤ Nat.ackermann k 1 := by
      rw [← h2]; exact Nat.ackermann_monotone_left 1 hk_ge
    rw [Nat.ackermann_succ]
    change Nat.ackermann k 1 + 2 ≤ Nat.ackermann k (Nat.ackermann k 1)
    have h4 := Nat.add_lt_ackermann k (j := Nat.ackermann k 1) (by omega)
    by_cases hk1 : k = 1
    · rw [hk1, Nat.ackermann_one, Nat.ackermann_one]; omega
    · omega
  have hbound : Nat.inverseAckermann (3 * m + 1) ≤ k + 1 :=
    (Nat.inverseAckermann_le_iff (by omega)).mpr (by omega)
  omega

/-- **Theorem `thm:LZSE_grammar_differ` (`main.tex:274-276, 336-344`)**: for arbitrarily large
length threshold `N₀`, there exists a string `T : List ℕ` with `N₀ ≤ T.length` whose smallest CFG
size `minCFGSize T` satisfies
`greedyLZSESize T * Nat.inverseAckermann (greedyLZSESize T) ≤ 1280 * minCFGSize T`
(and consequently `minLZSESize T * Nat.inverseAckermann (minLZSESize T) ≤ 1280 * minCFGSize T`). -/
theorem lzse_grammar_separation (N₀ : ℕ) :
    ∃ T : List ℕ, N₀ ≤ T.length ∧
      greedyLZSESize T * Nat.inverseAckermann (greedyLZSESize T) ≤ 1280 * minCFGSize T ∧
      minLZSESize T * Nat.inverseAckermann (minLZSESize T) ≤ 1280 * minCFGSize T := by
  let m := max 578 N₀
  have hm : 578 ≤ m := le_max_left _ _
  rcases orsp_lower_bound m hm with ⟨Q, hlb⟩
  let T := orspString Q
  have hlen : N₀ ≤ T.length := by
    have h1 := length_orspString_ge Q
    have h2 : N₀ ≤ m := le_max_right _ _
    dsimp only [T]
    omega
  have hgreedy : greedyLZSESize T = 3 * m + 1 := greedyLZSESize_orspString Q
  have hcfg : minSemigroupOps Q ≤ 5 * minCFGSize T := minSemigroupOps_le_five_mul_minCFGSize Q
  have hinv := inverseAckermann_three_mul_add_one_le m (by omega)
  have hmain :
      greedyLZSESize T * Nat.inverseAckermann (greedyLZSESize T) ≤ 1280 * minCFGSize T := by
    rw [hgreedy]
    have h1 : (3 * m + 1) * Nat.inverseAckermann (3 * m + 1) ≤
        (4 * m) * (2 * Nat.inverseAckermann m) :=
      Nat.mul_le_mul (by omega) hinv
    nlinarith
  have hopt : minLZSESize T * Nat.inverseAckermann (minLZSESize T) ≤ 1280 * minCFGSize T := by
    have hle := minLZSESize_le_greedyLZSESize T
    have hle_inv := Nat.inverseAckermann_mono hle
    exact le_trans (Nat.mul_le_mul hle hle_inv) hmain
  exact ⟨T, hlen, hmain, hopt⟩

end

end Papers.arxiv_2506_20107
