module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chin Ho Lee, Emanuele Viola, "Pseudorandom
   bits for non-commutative programs", arXiv:2506.01832, https://arxiv.org/abs/2506.01832.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_01832.Defs
public import Papers.arxiv_2506_01832.ForbesKelley
public import Papers.arxiv_2506_01832.SmallBiasTools
public import Papers.arxiv_2506_01832.ViolaPoly
public import Papers.arxiv_2506_01832.PGroupsPoly
public import Mathlib.Data.ZMod.Basic
import Cslib.Probability.StatisticalDistance
import CslibFrontier.Probability.SmallBias
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Log
import Mathlib.GroupTheory.PGroup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Variable-hashing reduction and `thm:fooling-p-groups`

This module proves the reusable variable-hashing reduction `hashReduceVars` and the main
any-order `p`-group PRG theorem `thm_fooling_p_groups` (`thm:fooling-p-groups`, Sections 2 & 4).
-/

public section

namespace Papers.arxiv_2506_01832

open Cslib Cslib.BitString Cslib.Probability Finset
open scoped BigOperators Cslib.Probability.PMF

/-! ### Reusable variable-hashing reduction (`n → 2^b` with seed `O(log(M/ε) + log log n)`) -/

private lemma card_filter_eq_block {n b : ℕ} {i j : Fin n} (hij : i ≠ j) :
    (Finset.univ.filter fun x : BitString (n * b) =>
      ∀ r : Fin b,
        x ⟨i.1 * b + r.1, by
          have h1 : i.1 * b + r.1 < (i.1 + 1) * b := by
            rw [Nat.add_mul, one_mul]; exact Nat.add_lt_add_left r.2 _
          exact h1.trans_le (Nat.mul_le_mul_right b (Nat.succ_le_of_lt i.2))⟩ =
        x ⟨j.1 * b + r.1, by
          have h1 : j.1 * b + r.1 < (j.1 + 1) * b := by
            rw [Nat.add_mul, one_mul]; exact Nat.add_lt_add_left r.2 _
          exact h1.trans_le (Nat.mul_le_mul_right b (Nat.succ_le_of_lt j.2))⟩).card * 2 ^ b =
    2 ^ (n * b) := by
  classical
  let idxOf (k : Fin n) (r : Fin b) : Fin (n * b) :=
    ⟨k.1 * b + r.1, by
      have h1 : k.1 * b + r.1 < (k.1 + 1) * b := by
        rw [Nat.add_mul, one_mul]; exact Nat.add_lt_add_left r.2 _
      exact h1.trans_le (Nat.mul_le_mul_right b (Nat.succ_le_of_lt k.2))⟩
  let idxJ : Finset (Fin (n * b)) := Finset.univ.image (idxOf j)
  have hnotI : ∀ r : Fin b, idxOf i r ∉ idxJ := by
    intro r hmem
    rcases Finset.mem_image.mp hmem with ⟨r', _, heq⟩
    have hv : j.1 * b + r'.1 = i.1 * b + r.1 := congrArg Fin.val heq
    have hb_pos : 0 < b := Fin.pos r
    have hdiv := congrArg (· / b) hv
    rw [mul_comm j.1 b, Nat.mul_add_div hb_pos, Nat.div_eq_of_lt r'.2, add_zero,
      mul_comm i.1 b, Nat.mul_add_div hb_pos, Nat.div_eq_of_lt r.2, add_zero] at hdiv
    exact hij (Fin.ext hdiv.symm)
  have hmemJ : ∀ r : Fin b, idxOf j r ∈ idxJ := fun r =>
    Finset.mem_image_of_mem _ (Finset.mem_univ r)
  have hmodJ : ∀ r : Fin b, (idxOf j r).1 % b = r.1 := fun r => by
    dsimp [idxOf]
    rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt r.2]
  let fpair : {x : BitString (n * b) // ∀ r : Fin b, x (idxOf i r) = x (idxOf j r)} ×
      BitString b ≃ BitString (n * b) :=
    { toFun := fun ⟨⟨x, _⟩, d⟩ idx =>
        if h : idx ∈ idxJ then
          let r : Fin b := ⟨idx.1 % b, Nat.mod_lt _ (by
            rcases Finset.mem_image.mp h with ⟨r', _, _⟩; exact Fin.pos r')⟩
          xor (x idx) (d r)
        else x idx
      invFun := fun y =>
        let d : BitString b := fun r => xor (y (idxOf i r)) (y (idxOf j r))
        let x : BitString (n * b) := fun idx =>
          if h : idx ∈ idxJ then
            let r : Fin b := ⟨idx.1 % b, Nat.mod_lt _ (by
              rcases Finset.mem_image.mp h with ⟨r', _, _⟩; exact Fin.pos r')⟩
            y (idxOf i r)
          else y idx
        ⟨⟨x, fun r => by
          simp only [x, hnotI r, hmemJ r, ↓reduceDIte]
          congr 2
          exact Fin.ext (hmodJ r).symm⟩, d⟩
      left_inv := fun ⟨⟨x, hx⟩, d⟩ => by
        apply Prod.ext
        · apply Subtype.ext; funext idx
          by_cases hJ : idx ∈ idxJ
          · rcases Finset.mem_image.mp hJ with ⟨r, _, rfl⟩
            simp only [hJ, ↓reduceDIte]
            have hr' : (⟨(idxOf j r).1 % b, Nat.mod_lt _ (Fin.pos r)⟩ : Fin b) = r :=
              Fin.ext (hmodJ r)
            rw [hr', hx r]
            simp only [hnotI r, ↓reduceDIte]
          · simp only [hJ, ↓reduceDIte]
        · funext r
          simp only [hnotI r, hmemJ r, ↓reduceDIte]
          have hr' : (⟨(idxOf j r).1 % b, Nat.mod_lt _ (Fin.pos r)⟩ : Fin b) = r :=
            Fin.ext (hmodJ r)
          rw [hr', hx r]
          cases x (idxOf j r) <;> cases d r <;> rfl
      right_inv := fun y => by
        funext idx
        by_cases hJ : idx ∈ idxJ
        · rcases Finset.mem_image.mp hJ with ⟨r, _, rfl⟩
          simp only [hJ, ↓reduceDIte]
          have hr' : (⟨(idxOf j r).1 % b, Nat.mod_lt _ (Fin.pos r)⟩ : Fin b) = r :=
            Fin.ext (hmodJ r)
          rw [hr']
          cases y (idxOf i r) <;> cases y (idxOf j r) <;> rfl
        · simp only [hJ, ↓reduceDIte] }
  have hcard_eq := Fintype.card_congr fpair
  simpa [Fintype.card_prod, Fintype.card_subtype, idxOf] using hcard_eq

/-- Hashing `Fin n → Fin (2^b)` via an almost `(2*b)`-wise independent distribution reduces any
function depending on at most `M` input variables to a function on `2^b` variables with error `ε`,
using seed length `O(log((M + 2) / ε) + log log (n + 2))`. -/
theorem hashReduceVars (n M : ℕ) {ε : ℝ} (hε : 0 < ε) :
    let b : ℕ := Nat.clog 2 (Nat.ceil ((2 : ℝ) * ((M : ℝ) + 1) ^ 2 / min ε 1) + 2)
    ∃ (sH : ℕ) (H : BitString sH → (Fin n → Fin (2 ^ b))),
      sH ≤ 12 * b + 4 * Nat.clog 2 (Nat.clog 2 (n + 2) + 2) + 24 ∧
      ∀ (S : Finset (Fin n)), S.card ≤ M →
        (∑ u : BitString sH with ¬ Set.InjOn (H u) (S : Set (Fin n)),
          ((uniformBits sH) u).toReal) ≤ ε := by
  classical
  intro b
  have hεm_pos : 0 < min ε 1 := lt_min hε zero_lt_one
  have hεm_le : min ε 1 ≤ ε := min_le_left _ _
  have hb_ge : (2 : ℝ) * ((M : ℝ) + 1) ^ 2 / min ε 1 ≤ (2 : ℝ) ^ b := by
    have h1 : Nat.ceil ((2 : ℝ) * ((M : ℝ) + 1) ^ 2 / min ε 1) + 2 ≤ 2 ^ b :=
      Nat.le_pow_clog (by decide : 1 < 2) _
    have h2 : (2 : ℝ) * ((M : ℝ) + 1) ^ 2 / min ε 1 ≤
        (Nat.ceil ((2 : ℝ) * ((M : ℝ) + 1) ^ 2 / min ε 1) : ℝ) := Nat.le_ceil _
    have h3 : ((Nat.ceil ((2 : ℝ) * ((M : ℝ) + 1) ^ 2 / min ε 1) + 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ b := by
      exact_mod_cast h1
    push_cast at h3
    linarith
  have h2b_pos : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
  -- Take a `δ`-almost `(2 * b)`-wise independent generator on `n * b` bits with `δ = 1 / 2^b`.
  let δ : ℝ := (2 : ℝ) ^ (-(b : ℤ))
  have hδ_pos : 0 < δ := by positivity
  let d : ℕ := max 1 (Nat.clog 2 (n * b + 1))
  let r : ℕ := max 1 ((2 * b + 1) / 2 + Nat.clog 2 (2 * b * d + 1) +
      Nat.clog 2 (Nat.ceil (1 / δ) + 1) + 1)
  let sH : ℕ := 2 * r
  obtain ⟨genH, hgenH⟩ := exists_almostKWiseIndep_generator (n * b) (2 * b) hδ_pos
  -- Decode `BitString (n * b)` into `Fin n → Fin (2 ^ b)`.
  let bitToFin (v : BitString b) : Fin (2 ^ b) :=
    (Fintype.equivFinOfCardEq (by simp : Fintype.card (BitString b) = 2 ^ b)) v
  let H : BitString sH → (Fin n → Fin (2 ^ b)) := fun u i =>
    bitToFin fun j : Fin b => genH u ⟨i.1 * b + j.1, by
      have : i.1 * b + j.1 < (i.1 + 1) * b := by nlinarith [j.2]
      exact this.trans_le (Nat.mul_le_mul_right b (Nat.succ_le_of_lt i.2))⟩
  refine ⟨sH, H, ?_, ?_⟩
  · -- Bound `sH = 2 * r` cleanly in terms of `b` and `LL_n = Nat.clog 2 (Nat.clog 2 (n + 2) + 2)`.
    let Ln : ℕ := Nat.clog 2 (n + 2)
    let LLn : ℕ := Nat.clog 2 (Ln + 2)
    have hinv_δ : Nat.clog 2 (Nat.ceil (1 / δ) + 1) ≤ b + 1 := by
      rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
      have h1 : 1 / δ = ((2 ^ b : ℕ) : ℝ) := by
        simp [δ, zpow_neg, zpow_natCast]
      rw [h1, Nat.ceil_natCast]
      have h2 : 1 ≤ 2 ^ b := Nat.one_le_pow b 2 (by decide)
      calc 2 ^ b + 1 ≤ 2 ^ b + 2 ^ b := by omega
        _ = 2 ^ (b + 1) := by ring
    have hd_le : d ≤ Ln + b + 2 := by
      dsimp [d]
      refine max_le (by omega) ?_
      rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
      have hn : n + 2 ≤ 2 ^ Ln := Nat.le_pow_clog (by decide : 1 < 2) _
      have hb : b + 1 ≤ 2 ^ (b + 1) := by
        have := Nat.lt_two_pow_self (n := b + 1); omega
      calc n * b + 1 ≤ (n + 2) * (b + 1) := by nlinarith
        _ ≤ 2 ^ Ln * 2 ^ (b + 1) := Nat.mul_le_mul hn hb
        _ = 2 ^ (Ln + b + 1) := by rw [← pow_add]; ring_nf
        _ ≤ 2 ^ (Ln + b + 2) := Nat.pow_le_pow_right (by decide) (by omega)
    have hlog_kd : Nat.clog 2 (2 * b * d + 1) ≤ LLn + 3 * b + 5 := by
      rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
      have hLn : Ln + 2 ≤ 2 ^ LLn := Nat.le_pow_clog (by decide : 1 < 2) _
      have hb2 : 2 * b + 1 ≤ 2 ^ (2 * b + 1) := by
        have := Nat.lt_two_pow_self (n := 2 * b + 1); omega
      have hbb : b + 1 ≤ 2 ^ (b + 1) := by
        have := Nat.lt_two_pow_self (n := b + 1); omega
      have hd_pow : d ≤ 2 ^ (LLn + b + 2) := by
        calc d ≤ Ln + b + 2 := hd_le
          _ ≤ (Ln + 2) * (b + 1) := by nlinarith
          _ ≤ 2 ^ LLn * 2 ^ (b + 1) := Nat.mul_le_mul hLn hbb
          _ = 2 ^ (LLn + b + 1) := by rw [← pow_add]; ring_nf
          _ ≤ 2 ^ (LLn + b + 2) := Nat.pow_le_pow_right (by decide) (by omega)
      calc 2 * b * d + 1 ≤ (2 * b + 1) * (d + 1) := by nlinarith
        _ ≤ 2 ^ (2 * b + 1) * (2 ^ (LLn + b + 2) + 2 ^ (LLn + b + 2)) := by
            have h1 : 1 ≤ 2 ^ (LLn + b + 2) := Nat.one_le_pow _ 2 (by decide)
            exact Nat.mul_le_mul hb2 (by omega)
        _ = 2 ^ (LLn + 3 * b + 4) := by
            have : 2 ^ (LLn + b + 2) + 2 ^ (LLn + b + 2) = 2 ^ (LLn + b + 3) := by ring
            rw [this, ← pow_add]; ring_nf
        _ ≤ 2 ^ (LLn + 3 * b + 5) := Nat.pow_le_pow_right (by decide) (by omega)
    dsimp [sH, r, LLn, Ln] at hinv_δ hlog_kd ⊢
    omega
  · intro S hS
    -- Union bound over distinct pairs `i ≠ j` in `S`.
    have hsub :
        (Finset.univ.filter fun u : BitString sH => ¬ Set.InjOn (H u) (S : Set (Fin n))) ⊆
        (S ×ˢ S).biUnion fun p =>
          if p.1 ≠ p.2 then Finset.univ.filter fun u : BitString sH => H u p.1 = H u p.2
          else ∅ := by
      intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      rw [Set.InjOn] at hu; push Not at hu
      rcases hu with ⟨i, hi, j, hj, heq, hne⟩
      rw [Finset.mem_biUnion]
      refine ⟨(i, j), Finset.mem_product.mpr ⟨hi, hj⟩, ?_⟩
      simp [hne, heq]
    have hpair : ∀ i j : Fin n, i ≠ j →
        (∑ u : BitString sH with H u i = H u j, ((uniformBits sH) u).toReal) ≤
          2 / (2 : ℝ) ^ b := by
      intro i j hne
      let idxI : Finset (Fin (n * b)) :=
        Finset.univ.image fun r : Fin b =>
          (⟨i.1 * b + r.1, by
            have : i.1 * b + r.1 < (i.1 + 1) * b := by nlinarith [r.2]
            exact this.trans_le (Nat.mul_le_mul_right b (Nat.succ_le_of_lt i.2))⟩ : Fin (n * b))
      let idxJ : Finset (Fin (n * b)) :=
        Finset.univ.image fun r : Fin b =>
          (⟨j.1 * b + r.1, by
            have : j.1 * b + r.1 < (j.1 + 1) * b := by nlinarith [r.2]
            exact this.trans_le (Nat.mul_le_mul_right b (Nat.succ_le_of_lt j.2))⟩ : Fin (n * b))
      let T : Finset (Fin (n * b)) := idxI ∪ idxJ
      have hTcard : T.card ≤ 2 * b := by
        calc (idxI ∪ idxJ).card ≤ idxI.card + idxJ.card := Finset.card_union_le _ _
          _ ≤ b + b := add_le_add (Finset.card_image_le.trans (by simp))
              (Finset.card_image_le.trans (by simp))
          _ = 2 * b := by ring
      have hdisj : Disjoint idxI idxJ := by
        rw [Finset.disjoint_left]
        intro x hxI hxJ
        rcases Finset.mem_image.mp hxI with ⟨r₁, _, hr₁⟩
        rcases Finset.mem_image.mp hxJ with ⟨r₂, _, hr₂⟩
        have heq : i.1 * b + r₁.1 = j.1 * b + r₂.1 := by
          have := congrArg Fin.val (hr₁.trans hr₂.symm); exact this
        have hdiv : i.1 = j.1 := by
          have hbpos : 0 < b := Fin.pos r₁
          have h1 : (i.1 * b + r₁.1) / b = i.1 := by
            rw [mul_comm _ b, Nat.mul_add_div hbpos, Nat.div_eq_of_lt r₁.2, add_zero]
          have h2 : (j.1 * b + r₂.1) / b = j.1 := by
            rw [mul_comm _ b, Nat.mul_add_div hbpos, Nat.div_eq_of_lt r₂.2, add_zero]
          rw [← h1, ← h2, heq]
        exact hne (Fin.ext hdiv)
      -- Event `H u i = H u j` is a function of `T.restrict (genH u)`.
      let eqTest (v : T → Bool) : Bool :=
        decide (∀ r : Fin b,
          v ⟨⟨i.1 * b + r.1, by
              have : i.1 * b + r.1 < (i.1 + 1) * b := by nlinarith [r.2]
              exact this.trans_le (Nat.mul_le_mul_right b (Nat.succ_le_of_lt i.2))⟩,
            Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ r))⟩ =
          v ⟨⟨j.1 * b + r.1, by
              have : j.1 * b + r.1 < (j.1 + 1) * b := by nlinarith [r.2]
              exact this.trans_le (Nat.mul_le_mul_right b (Nat.succ_le_of_lt j.2))⟩,
            Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ r))⟩)
      have heq_iff : ∀ u : BitString sH,
          H u i = H u j ↔ eqTest (T.restrict (genH u)) = true := by
        intro u
        dsimp only [H, bitToFin, eqTest]
        rw [Equiv.apply_eq_iff_eq, decide_eq_true_eq]
        simp only [Finset.restrict]
        constructor
        · intro h r; exact congrFun h r
        · intro h; funext r; exact h r
      have hdist_T := hgenH T hTcard
      have hunif_restrict : (uniformBits (n * b)).map T.restrict =
          PMF.uniformOfFintype (T → Bool) := by
        ext v
        simp only [PMF.map_apply, uniformBits_eq_uniformOfFintype, PMF.uniformOfFintype_apply,
          tsum_fintype,
          Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        let eSplit : BitString (n * b) ≃ (T → Bool) × ({x : Fin (n * b) // x ∉ T} → Bool) :=
          { toFun := fun x => (T.restrict x, fun y => x y.1)
            invFun := fun p idx => if h : idx ∈ T then p.1 ⟨idx, h⟩ else p.2 ⟨idx, h⟩
            left_inv := fun x => by
              funext idx; by_cases h : idx ∈ T <;> simp [Finset.restrict, h]
            right_inv := fun ⟨a, c⟩ => by
              apply Prod.ext
              · funext ⟨idx, h⟩; simp [Finset.restrict, h]
              · funext ⟨idx, h⟩; simp [h] }
        have hcard_filt :
            (Finset.univ.filter fun x : BitString (n * b) => v = T.restrict x).card * 2 ^ T.card =
              2 ^ (n * b) := by
          let eF : {x : BitString (n * b) // v = T.restrict x} ≃
              ({x : Fin (n * b) // x ∉ T} → Bool) :=
            { toFun := fun ⟨x, _⟩ y => x y.1
              invFun := fun c => ⟨eSplit.symm (v, c), by
                funext ⟨idx, h⟩; simp [eSplit, Finset.restrict, h]⟩
              left_inv := fun ⟨x, hx⟩ => by
                apply Subtype.ext; funext idx
                by_cases h : idx ∈ T
                · have := congrFun hx ⟨idx, h⟩; simp [eSplit, Finset.restrict, h, this]
                · simp [eSplit, h]
              right_inv := fun c => by funext ⟨idx, h⟩; simp [eSplit, h] }
          have hc1 : (Finset.univ.filter fun x : BitString (n * b) => v = T.restrict x).card =
              2 ^ (Fintype.card {x : Fin (n * b) // x ∉ T}) := by
            rw [← Fintype.card_subtype, Fintype.card_congr eF]
            simp [Fintype.card_bool]
          have hcomp : Fintype.card {x : Fin (n * b) // x ∉ T} + T.card = n * b := by
            have h1 := Fintype.card_subtype_compl (p := fun x : Fin (n * b) => x ∈ T)
            have h2 : Fintype.card {x : Fin (n * b) // x ∈ T} = T.card := Fintype.card_coe T
            have h3 : Fintype.card (Fin (n * b)) = n * b := Fintype.card_fin _
            have hle : Fintype.card {x : Fin (n * b) // x ∈ T} ≤ Fintype.card (Fin (n * b)) :=
              Fintype.card_subtype_le _
            omega
          rw [hc1, ← pow_add, hcomp]
        have hcast : ((Finset.univ.filter fun x : BitString (n * b) => v = T.restrict x).card :
            ENNReal) * ((2 ^ T.card : ℕ) : ENNReal) = ((2 ^ (n * b) : ℕ) : ENNReal) := by
          exact_mod_cast hcard_filt
        have hne1 : ((2 ^ (n * b) : ℕ) : ENNReal) ≠ 0 := by positivity
        have htop1 : ((2 ^ (n * b) : ℕ) : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
        have hne2 : ((2 ^ T.card : ℕ) : ENNReal) ≠ 0 := by positivity
        have htop2 : ((2 ^ T.card : ℕ) : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
        have hcardT : Fintype.card T = T.card := Fintype.card_coe T
        rw [hcardT]
        rw [← ENNReal.mul_left_inj hne2 htop2, mul_assoc,
          mul_comm ((2 ^ (n * b) : ℕ) : ENNReal)⁻¹, ← mul_assoc, hcast,
          ENNReal.mul_inv_cancel hne1 htop1, ENNReal.inv_mul_cancel hne2 htop2]
      have hdist_bool :
          dist (((uniformBits sH).map (fun u => T.restrict (genH u))).map eqTest)
            (((uniformBits (n * b)).map T.restrict).map eqTest) ≤ δ :=
        (Cslib.Probability.PMF.dist_map_le _ _ eqTest).trans (by
          rw [hunif_restrict]
          have hcomp_eq : (uniformBits sH).map (fun u => T.restrict (genH u)) =
              (genDist genH).map T.restrict := by
            rw [genDist_eq_map, PMF.map_comp]; rfl
          rw [hcomp_eq]
          exact hdist_T)
      -- Under `uniformBits (n * b)`, `Pr[eqTest (T.restrict x) = true] = 1 / 2^b`.
      have hunif_eq :
          ((((uniformBits (n * b)).map T.restrict).map eqTest) true).toReal = 1 / (2 : ℝ) ^ b := by
        rw [PMF.map_comp, PMF.map_apply, tsum_fintype,
          ENNReal.toReal_sum (fun _ _ => by
            split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top])]
        simp only [uniformBits_eq_uniformOfFintype, PMF.uniformOfFintype_apply, Fintype.card_fun,
          Fintype.card_bool,
          Fintype.card_fin, Function.comp_apply, apply_ite ENNReal.toReal, ENNReal.toReal_zero]
        have hfilt_sum :
            (∑ a : BitString (n * b),
              if true = eqTest (T.restrict a) then ((2 ^ (n * b) : ℕ) : ENNReal)⁻¹.toReal else 0) =
            ∑ _a ∈ Finset.univ.filter (fun x : BitString (n * b) => true = eqTest (T.restrict x)),
              ((2 ^ (n * b) : ℕ) : ENNReal)⁻¹.toReal := by
          rw [Finset.sum_filter]
        rw [hfilt_sum, Finset.sum_const, nsmul_eq_mul, ENNReal.toReal_inv,
          ENNReal.toReal_natCast, Nat.cast_pow, Nat.cast_ofNat]
        -- Count strings `x : BitString (n * b)` where block `i` equals block `j`.
        have hcnt :
            (Finset.univ.filter fun x : BitString (n * b) =>
              true = eqTest (T.restrict x)).card * 2 ^ b = 2 ^ (n * b) := by
          have hfilt_eq :
              (Finset.univ.filter fun x : BitString (n * b) => true = eqTest (T.restrict x)) =
              Finset.univ.filter fun x : BitString (n * b) =>
                ∀ r : Fin b,
                  x ⟨i.1 * b + r.1, by
                    have h1 : i.1 * b + r.1 < (i.1 + 1) * b := by
                      rw [Nat.add_mul, one_mul]; exact Nat.add_lt_add_left r.2 _
                    exact h1.trans_le (Nat.mul_le_mul_right b (Nat.succ_le_of_lt i.2))⟩ =
                  x ⟨j.1 * b + r.1, by
                    have h1 : j.1 * b + r.1 < (j.1 + 1) * b := by
                      rw [Nat.add_mul, one_mul]; exact Nat.add_lt_add_left r.2 _
                    exact h1.trans_le (Nat.mul_le_mul_right b (Nat.succ_le_of_lt j.2))⟩ := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, eqTest,
              eq_comm (a := true)]
            rw [decide_eq_true_iff]
            rfl
          rw [hfilt_eq]
          exact card_filter_eq_block hne
        have hcnt_r : ((Finset.univ.filter fun x : BitString (n * b) =>
            true = eqTest (T.restrict x)).card : ℝ) * (2 : ℝ) ^ b = (2 : ℝ) ^ (n * b) := by
          exact_mod_cast hcnt
        have h2nb : ((2 : ℝ) ^ (n * b)) ≠ 0 := by positivity
        have h2b : ((2 : ℝ) ^ b) ≠ 0 := by positivity
        calc ((Finset.univ.filter fun x : BitString (n * b) =>
                true = eqTest (T.restrict x)).card : ℝ) * ((2 : ℝ) ^ (n * b))⁻¹
            = (((Finset.univ.filter fun x : BitString (n * b) =>
                true = eqTest (T.restrict x)).card : ℝ) * (2 : ℝ) ^ b) *
                ((2 : ℝ) ^ (n * b))⁻¹ * ((2 : ℝ) ^ b)⁻¹ := by field_simp
          _ = (2 : ℝ) ^ (n * b) * ((2 : ℝ) ^ (n * b))⁻¹ * ((2 : ℝ) ^ b)⁻¹ := by rw [hcnt_r]
          _ = 1 / (2 : ℝ) ^ b := by field_simp
      -- Bound `Pr[H u i = H u j] ≤ Pr_U[...] + δ = 2 / 2^b`.
      have hpr_eq :
          (∑ u : BitString sH with H u i = H u j, ((uniformBits sH) u).toReal) =
          ((((uniformBits sH).map (fun u => T.restrict (genH u))).map eqTest) true).toReal := by
        rw [PMF.map_comp, PMF.map_apply, tsum_fintype,
          ENNReal.toReal_sum (fun _ _ => by
            split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top])]
        simp only [Function.comp_apply, apply_ite ENNReal.toReal, ENNReal.toReal_zero]
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun u _ => ?_
        by_cases h : H u i = H u j
        · have h' := ((heq_iff u).mp h).symm
          simp only [h, h', ↓reduceIte]
        · have h' : ¬ (true = eqTest (T.restrict (genH u))) :=
            fun he => h ((heq_iff u).mpr he.symm)
          simp only [h, h', ↓reduceIte]
      rw [hpr_eq]
      have hdiff :
          |((((uniformBits sH).map (fun u => T.restrict (genH u))).map eqTest) true).toReal -
            ((((uniformBits (n * b)).map T.restrict).map eqTest) true).toReal| ≤ δ := by
        set P1 := ((uniformBits sH).map (fun u => T.restrict (genH u))).map eqTest
        set P2 := ((uniformBits (n * b)).map T.restrict).map eqTest
        have hs1 : (P1 true).toReal + (P1 false).toReal = 1 := by
          simpa [Fintype.sum_bool] using Cslib.Probability.PMF.sum_toReal P1
        have hs2 : (P2 true).toReal + (P2 false).toReal = 1 := by
          simpa [Fintype.sum_bool] using Cslib.Probability.PMF.sum_toReal P2
        have hdist_eq : dist P1 P2 = |(P1 true).toReal - (P2 true).toReal| := by
          rw [Cslib.Probability.PMF.dist_eq, Fintype.sum_bool]
          have hneg : (P1 false).toReal - (P2 false).toReal =
              -((P1 true).toReal - (P2 true).toReal) := by linarith
          rw [hneg, abs_neg]; ring
        rw [← hdist_eq]
        exact hdist_bool
      have hδ_eq : δ = 1 / (2 : ℝ) ^ b := by
        simp [δ, zpow_neg, zpow_natCast]
      rw [hunif_eq] at hdiff
      have hle := (abs_le.mp hdiff).2
      have htwo : (2 : ℝ) / (2 : ℝ) ^ b = 1 / (2 : ℝ) ^ b + 1 / (2 : ℝ) ^ b := by ring
      linarith
    have hbiUnion_le : ∀ (s : Finset (Fin n × Fin n)) (t : Fin n × Fin n → Finset (BitString sH))
        (f : BitString sH → ℝ), (∀ x, 0 ≤ f x) →
        (∑ x ∈ s.biUnion t, f x) ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
      intro s t f hf
      refine Finset.induction_on s (by simp) ?_
      intro a s' ha ih
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      have hunion : (∑ x ∈ t a ∪ s'.biUnion t, f x) ≤
          (∑ x ∈ t a, f x) + ∑ x ∈ s'.biUnion t, f x := by
        have h1 := Finset.sum_union_inter (s₁ := t a) (s₂ := s'.biUnion t) (f := f)
        have h2 : 0 ≤ ∑ x ∈ t a ∩ s'.biUnion t, f x := Finset.sum_nonneg fun x _ => hf x
        linarith
      linarith
    calc ∑ u : BitString sH with ¬ Set.InjOn (H u) (S : Set (Fin n)),
            ((uniformBits sH) u).toReal
        ≤ ∑ u ∈ (S ×ˢ S).biUnion (fun p =>
            if p.1 ≠ p.2 then Finset.univ.filter fun u : BitString sH => H u p.1 = H u p.2
            else ∅), ((uniformBits sH) u).toReal :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => ENNReal.toReal_nonneg
      _ ≤ ∑ p ∈ S ×ˢ S, ∑ u ∈ (if p.1 ≠ p.2 then
            Finset.univ.filter fun u : BitString sH => H u p.1 = H u p.2 else ∅),
            ((uniformBits sH) u).toReal :=
          hbiUnion_le _ _ _ (fun _ => ENNReal.toReal_nonneg)
      _ ≤ ∑ _p ∈ S ×ˢ S, (2 : ℝ) / (2 : ℝ) ^ b := by
          refine Finset.sum_le_sum fun p _ => ?_
          split_ifs with hne
          · exact hpair p.1 p.2 hne
          · simp only [Finset.sum_empty]; positivity
      _ = (S.card : ℝ) ^ 2 * (2 / (2 : ℝ) ^ b) := by
          simp [Finset.card_product, sq]
      _ ≤ ((M : ℝ) + 1) ^ 2 * (2 / (2 : ℝ) ^ b) := by
          gcongr
          have : (S.card : ℝ) ≤ (M : ℝ) := by exact_mod_cast hS
          linarith
      _ ≤ min ε 1 := by
          rw [mul_div_assoc', div_le_iff₀ h2b_pos]
          have := (div_le_iff₀ hεm_pos).mp hb_ge
          linarith
      _ ≤ ε := hεm_le

/-! ### Core `p`-group PRG analysis -/

/-- List-form spill-free `p`-group PRG error bound: for any finite `p`-group `G` (`|G| = p ^ k`),
if `X` is `γ`-biased on `BitString n` and `Ys` is a list of `(p - 1) * pGroupPolyDeg p k`
`δ`-biased distributions on `Fin n → ZMod p`, then `X ⊕ projModPToBits (pmfSumModPList Ys)` fools
every spill-free `(ℓ, 1, 0)`-block product over `G`. -/
theorem pGroup_xor_poly_fools_spillFree_list {p k : ℕ} [Fact p.Prime]
    {G : Type*} [Group G] [Fintype G]
    (hcard : Fintype.card G = p ^ k) (n ℓ : ℕ) {ε : ℝ} (hε : 0 < ε)
    {X : PMF (BitString n)} {Ys : List (PMF (Fin n → ZMod p))}
    {γ δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hX : IsSmallBias γ X)
    (hlen : Ys.length = (p - 1) * pGroupPolyDeg p k)
    (hYs : ∀ Y ∈ Ys, IsSmallBiasModP δ Y)
    (hγ : γ ≤ (ε / 2 / (16 * (Fintype.card G : ℝ) ^ 3 * ((ℓ : ℝ) + 1) *
        (2 * (2 * (Fintype.card G : ℝ) ^ 2)) ^
          (p * Nat.ceil (Real.log (4 * (Fintype.card G : ℝ) * ((ℓ : ℝ) + 1) / (ε / 2)) + 1)))) ^ 2)
    (hδ : 2 * Real.sqrt ((p : ℝ) ^ k) *
        δ ^ ((2 : ℝ) ^ (-(((p - 1) * pGroupPolyDeg p k - 1 : ℕ) : ℤ))) ≤ ε / 2)
    (B : BlockProduct n ℓ 1 0 G)
    (hconst : ∀ a, B.spillPrefix a = 1 ∧ ∀ i, B.spillAfter i a = 1) :
    let Z : PMF (BitString n) := (pmfSumModPList Ys).map projModPToBits
    FoolsFn (pmfXor X Z) ε B.eval := by
  classical
  intro Z
  simp only [foolsFn_iff]
  have hp : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  have hε2 : 0 < ε / 2 := half_pos hε
  -- Step 1: By `lem_FK`, `X ⊕ N_p` `(ε / 2)`-fools `B.eval`.
  have hFK := (lem_FK (G := G) hp2 n ℓ hε2).2 X (hX.mono hγ) B hconst
  -- Step 2: For every fixed `x : BitString n`, `z ↦ B.eval (bitXor x z)` is computed by a
  -- `k`-tuple of degree-`≤ pGroupPolyDeg p k` polynomials over `ZMod p`, so `Z` `(ε / 2)`-fools
  -- `z ↦ B.eval (bitXor x z)` against `N_p`!
  have hstep2_fixed : ∀ x : BitString n,
      dist (Z.map fun z => B.eval (bitXor x z))
        ((biasedNoise n p).map fun z => B.eval (bitXor x z)) ≤ ε / 2 := by
    intro x
    by_cases hn0 : n = 0
    · subst hn0
      have hEq : Z = biasedNoise 0 p := by
        ext z
        have h1 : Z z = 1 := by
          have hs := Z.tsum_coe
          rw [tsum_fintype, Finset.sum_eq_single z] at hs
          · exact hs
          · intro b _ hb; exact absurd (Subsingleton.elim b z) hb
          · intro hz; exact absurd (Finset.mem_univ z) hz
        have h2 : biasedNoise 0 p z = 1 := by
          have hs := (biasedNoise 0 p).tsum_coe
          rw [tsum_fintype, Finset.sum_eq_single z] at hs
          · exact hs
          · intro b _ hb; exact absurd (Subsingleton.elim b z) hb
          · intro hz; exact absurd (Finset.mem_univ z) hz
        rw [h1, h2]
      rw [hEq, dist_self]; linarith
    · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
      let j0 : Fin n := ⟨0, hn_pos⟩
      obtain ⟨e', _, hgen⟩ := lem_p_group_word_polynomial_general (p := p) k G hcard
      let blockIdx (i : Fin ℓ) : Fin n :=
        if h : (B.blocks i).Nonempty then h.choose else j0
      let valAt (i : Fin ℓ) (b : Bool) : G :=
        B.blockFn i (fun a => if a.1 = blockIdx i then xor (x a.1) b else x a.1)
      have hfactor_eq : ∀ (i : Fin ℓ) (z : BitString n),
          B.blockFn i ((B.blocks i).restrict (bitXor x z)) =
            if z (blockIdx i) then valAt i true else valAt i false := by
        intro i z
        cases hz : z (blockIdx i) <;>
        · dsimp [valAt]
          congr 1; funext ⟨a, ha⟩
          simp only [Finset.restrict]
          by_cases hne : (B.blocks i).Nonempty
          · have hcard1 : (B.blocks i).card ≤ 1 := B.card_blocks i
            have ha_eq : a = blockIdx i := by
              have hmem : hne.choose ∈ B.blocks i := hne.choose_spec
              have hsub := Finset.card_le_one.mp hcard1 a ha hne.choose hmem
              simpa [blockIdx, hne] using hsub
            simp only [ha_eq, ↓reduceIte, bitXor_apply, hz]
          · exact absurd ⟨a, ha⟩ hne
      let P : Fin ℓ → Fin k → MvPolynomial (Fin n) (ZMod p) := fun i r =>
        MvPolynomial.C (e' (valAt i false) r) +
        MvPolynomial.C (e' (valAt i true) r - e' (valAt i false) r) *
          MvPolynomial.X (blockIdx i)
      have hPdeg : ∀ i r, (P i r).totalDegree ≤ 1 := by
        intro i r
        refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X, zero_add]
      obtain ⟨Q, hQdeg, hQeval⟩ := hgen n ℓ 1 P hPdeg
      have heval_eq : ∀ z : BitString n,
          B.eval (bitXor x z) =
            e'.symm (fun r =>
              MvPolynomial.eval (fun j => if z j then (1 : ZMod p) else 0) (Q r)) := by
        intro z
        apply e'.injective
        rw [Equiv.apply_symm_apply, ← hQeval (fun j => if z j then (1 : ZMod p) else 0)]
        congr 1
        simp only [BlockProduct.eval_eq_prod]
        rw [(hconst _).1, one_mul]
        have hlist :
            ((List.finRange ℓ).map fun i =>
              B.blockFn i ((B.blocks i).restrict (bitXor x z)) *
                B.spillAfter i (B.spill.restrict (bitXor x z))) =
            ((List.finRange ℓ).map fun i =>
              e'.symm (fun r => MvPolynomial.eval
                (fun j => if z j then (1 : ZMod p) else 0) (P i r))) := by
          refine List.map_congr_left fun i _ => ?_
          rw [(hconst _).2 i, mul_one, hfactor_eq i z]
          symm
          apply e'.injective
          rw [Equiv.apply_symm_apply]
          funext r
          simp only [P, map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
          cases hz : z (blockIdx i) <;> simp
        rw [hlist]
      have hfun_eq : (fun z : BitString n => B.eval (bitXor x z)) =
          e'.symm ∘ (fun z r => MvPolynomial.eval
            (fun j => if z j then (1 : ZMod p) else 0) (Q r)) :=
        funext heval_eq
      rw [hfun_eq, ← PMF.map_comp, ← PMF.map_comp]
      refine (Cslib.Probability.PMF.dist_map_le _ _ e'.symm).trans ?_
      have hcor := cor_Np_fool_polynomial_list (p := p) (n := n) (k := k)
        (d := pGroupPolyDeg p k) (pGroupPolyDeg_pos p k) hδ0 hδ1 hlen hYs Q
        (fun r => by simpa using hQdeg r)
      have hD_pos : 1 ≤ (p - 1) * pGroupPolyDeg p k :=
        Nat.mul_pos (by omega) (pGroupPolyDeg_pos p k)
      have hexp_eq : -((((p - 1) * pGroupPolyDeg p k : ℕ) : ℤ) - 1) =
          -(((p - 1) * pGroupPolyDeg p k - 1 : ℕ) : ℤ) := by
        rw [Nat.cast_sub hD_pos]; push_cast; ring
      dsimp only at hcor
      rw [hexp_eq] at hcor
      exact hcor.trans hδ
  -- Step 3: Average `hstep2_fixed` over `x ~ X` and apply triangle inequality with `hFK`!
  have hstep2 :
      dist ((pmfXor X Z).map B.eval) ((pmfXor X (biasedNoise n p)).map B.eval) ≤ ε / 2 := by
    rw [Cslib.Probability.PMF.dist_eq]
    have hprob_xor : ∀ (W : PMF (BitString n)) (g : G),
        (((pmfXor X W).map B.eval) g).toReal =
          ∑ x : BitString n, (X x).toReal * ((W.map fun z => B.eval (bitXor x z)) g).toReal := by
      intro W g
      rw [pmfXor_eq_bind, PMF.map_bind, PMF.bind_apply, tsum_fintype,
        ENNReal.toReal_sum (fun x _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
          (PMF.apply_ne_top _ _))]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [ENNReal.toReal_mul, PMF.map_comp]
      rfl
    calc (∑ g : G, |(((pmfXor X Z).map B.eval) g).toReal -
            (((pmfXor X (biasedNoise n p)).map B.eval) g).toReal|) / 2
        = (∑ g : G, |∑ x : BitString n, (X x).toReal *
            (((Z.map fun z => B.eval (bitXor x z)) g).toReal -
             (((biasedNoise n p).map fun z => B.eval (bitXor x z)) g).toReal)|) / 2 := by
            congr 1; refine Finset.sum_congr rfl fun g _ => ?_
            rw [hprob_xor Z g, hprob_xor (biasedNoise n p) g, ← Finset.sum_sub_distrib]
            congr 1; refine Finset.sum_congr rfl fun x _ => by ring
      _ ≤ (∑ g : G, ∑ x : BitString n, (X x).toReal *
            |((Z.map fun z => B.eval (bitXor x z)) g).toReal -
             (((biasedNoise n p).map fun z => B.eval (bitXor x z)) g).toReal|) / 2 := by
            gcongr
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            refine Finset.sum_le_sum fun x _ => ?_
            rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      _ = ∑ x : BitString n, (X x).toReal *
            dist (Z.map fun z => B.eval (bitXor x z))
              ((biasedNoise n p).map fun z => B.eval (bitXor x z)) := by
            rw [Finset.sum_comm, Finset.sum_div]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [← Finset.mul_sum, mul_div_assoc, Cslib.Probability.PMF.dist_eq]
      _ ≤ ∑ x : BitString n, (X x).toReal * (ε / 2) :=
            Finset.sum_le_sum fun x _ =>
              mul_le_mul_of_nonneg_left (hstep2_fixed x) ENNReal.toReal_nonneg
      _ = ε / 2 := by
            rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
  exact (dist_triangle _ ((pmfXor X (biasedNoise n p)).map B.eval) _).trans
    (by rw [foolsFn_iff] at hFK; linarith [hstep2, hFK])

/-- Spill-free `p`-group PRG error bound. -/
theorem pGroup_xor_poly_fools_spillFree {p k : ℕ} [Fact p.Prime]
    {G : Type*} [Group G] [Fintype G]
    (hcard : Fintype.card G = p ^ k) (n ℓ : ℕ) {ε : ℝ} (hε : 0 < ε)
    {X : PMF (BitString n)} {Y : PMF (Fin n → ZMod p)}
    {γ δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hX : IsSmallBias γ X) (hY : IsSmallBiasModP δ Y)
    (hγ : γ ≤ (ε / 2 / (16 * (Fintype.card G : ℝ) ^ 3 * ((ℓ : ℝ) + 1) *
        (2 * (2 * (Fintype.card G : ℝ) ^ 2)) ^
          (p * Nat.ceil (Real.log (4 * (Fintype.card G : ℝ) * ((ℓ : ℝ) + 1) / (ε / 2)) + 1)))) ^ 2)
    (hδ : 2 * Real.sqrt ((p : ℝ) ^ k) *
        δ ^ ((2 : ℝ) ^ (-(((p - 1) * pGroupPolyDeg p k - 1 : ℕ) : ℤ))) ≤ ε / 2)
    (B : BlockProduct n ℓ 1 0 G)
    (hconst : ∀ a, B.spillPrefix a = 1 ∧ ∀ i, B.spillAfter i a = 1) :
    let Ddeg := (p - 1) * pGroupPolyDeg p k
    let Z : PMF (BitString n) := (pmfSumModP Ddeg Y).map projModPToBits
    FoolsFn (pmfXor X Z) ε B.eval := by
  intro Ddeg Z
  dsimp [Z]
  rw [pmfSumModP_eq_pmfSumModPList]
  exact pGroup_xor_poly_fools_spillFree_list hcard n ℓ hε hδ0 hδ1 hX
    (Ys := List.replicate Ddeg Y) List.length_replicate
    (fun W hW => by rw [List.mem_replicate.mp hW |>.2]; exact hY) hγ hδ B hconst

/-- Pushing forward uniform bits through a `d`-fold sum generator equals `pmfSumModP`. -/
theorem pmfSumModP_map_uniform {p n sY : ℕ} [NeZero p] (genY : BitString sY → (Fin n → ZMod p)) :
    ∀ d : ℕ,
      pmfSumModP d ((uniformBits sY).map genY) =
        (PMF.uniformOfFintype (Fin d → BitString sY)).map
          (fun uYs => ∑ t : Fin d, genY (uYs t)) := by
  intro d
  induction d with
  | zero =>
    ext z
    simp [pmfSumModP_zero, PMF.map_apply, PMF.uniformOfFintype_apply, PMF.pure_apply]
  | succ d ih =>
    simp only [pmfSumModP_succ, ih, pmfAddModP_eq_bind]
    rw [PMF.bind_map]
    let eCons : (Fin d → BitString sY) × BitString sY ≃ (Fin (d + 1) → BitString sY) :=
      { toFun := fun ⟨uRest, u0⟩ => Fin.cons u0 uRest
        invFun := fun f => (Fin.tail f, f 0)
        left_inv := fun ⟨uRest, u0⟩ => by
          apply Prod.ext
          · funext t; simp [Fin.tail]
          · simp
        right_inv := fun f => by
          funext t; refine Fin.cases ?_ ?_ t <;> simp [Fin.tail] }
    ext z
    simp only [PMF.bind_apply, PMF.map_comp, PMF.map_apply, uniformBits_eq_uniformOfFintype,
      PMF.uniformOfFintype_apply, tsum_fintype, Function.comp_apply]
    have hcard_eq : (Fintype.card (Fin (d + 1) → BitString sY) : ENNReal) =
        (Fintype.card (Fin d → BitString sY) : ENNReal) *
          (Fintype.card (BitString sY) : ENNReal) := by
      have := Fintype.card_congr eCons
      rw [Fintype.card_prod] at this
      exact_mod_cast this.symm
    rw [hcard_eq, ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (ENNReal.natCast_ne_top _))]
    simp_rw [Finset.mul_sum]
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv eCons _ _ fun ⟨uRest, u0⟩ => ?_
    have hsum_cons :
        (∑ t : Fin (d + 1), genY (eCons (uRest, u0) t)) =
        (∑ t : Fin d, genY (uRest t)) + genY u0 := by
      rw [Fin.sum_univ_succ, add_comm]
      refine congrArg (· + genY u0) (Finset.sum_congr rfl fun t _ => ?_)
      simp [eCons]
    rw [hsum_cons]
    split_ifs <;> simp

/-- Simple ceiling-log bound: if `x ≤ (2 : ℝ) ^ B`, then `Nat.clog 2 (Nat.ceil x + 2) ≤ B + 2`. -/
theorem clog_two_ceil_add_two_le {x : ℝ} {B : ℕ} (hx : x ≤ (2 : ℝ) ^ B) :
    Nat.clog 2 (Nat.ceil x + 2) ≤ B + 2 := by
  rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
  have h1 : Nat.ceil x ≤ 2 ^ B := by
    rw [Nat.ceil_le]
    exact_mod_cast hx
  have h2 : 2 ≤ 2 ^ B + 2 ^ B := by
    have : 1 ≤ 2 ^ B := Nat.one_le_pow B 2 (by decide)
    omega
  calc Nat.ceil x + 2 ≤ 2 ^ B + (2 ^ B + 2 ^ B) := by omega
    _ ≤ 2 ^ B * 4 := by omega
    _ = 2 ^ (B + 2) := by ring

/-- For any real `y`, `y ≤ (2 : ℝ) ^ (2 * Nat.ceil (Real.log (max y 1)))`. -/
theorem le_two_pow_two_mul_ceil_log {y : ℝ} :
    y ≤ (2 : ℝ) ^ (2 * Nat.ceil (Real.log (max y 1))) := by
  have hy1 : 1 ≤ max y 1 := le_max_right y 1
  have hlog_nn : 0 ≤ Real.log (max y 1) := Real.log_nonneg hy1
  have hL : Real.log (max y 1) ≤ (Nat.ceil (Real.log (max y 1)) : ℝ) := Nat.le_ceil _
  have hexp4 : Real.exp 1 ≤ (4 : ℝ) := by linarith [Real.exp_one_lt_d9]
  calc y ≤ max y 1 := le_max_left y 1
    _ = Real.exp (Real.log (max y 1)) := (Real.exp_log (lt_of_lt_of_le zero_lt_one hy1)).symm
    _ ≤ Real.exp (Nat.ceil (Real.log (max y 1)) : ℝ) := Real.exp_le_exp.mpr hL
    _ = (Real.exp 1) ^ (Nat.ceil (Real.log (max y 1))) := by
        rw [← Real.exp_nat_mul, mul_one]
    _ ≤ (4 : ℝ) ^ (Nat.ceil (Real.log (max y 1))) :=
        pow_le_pow_left₀ (Real.exp_pos 1).le hexp4 _
    _ = (2 : ℝ) ^ (2 * Nat.ceil (Real.log (max y 1))) := by
        rw [pow_mul]; norm_num

/-- **Theorem `thm:fooling-p-groups`** (Section 2 & 4): for every finite `p`-group `G`, there is a
constant `c_G : ℕ` (depending only on `G`) such that for every length `n : ℕ` and every error
`ε > 0`, there is an explicit pseudorandom generator `P : BitString s → BitString n` with seed
length `s ≤ c_G * (Nat.clog 2 (n + 2) + Nat.ceil (Real.log (1 / min ε 1)) + 1)` that `ε`-fools
every length-`n` group program over `G` in any order. -/
theorem thm_fooling_p_groups {p : ℕ} [Fact p.Prime]
    {G : Type*} [Group G] [Fintype G] (hG : IsPGroup p G) :
    ∃ c_G : ℕ, ∀ (n : ℕ) {ε : ℝ}, 0 < ε →
      ∃ (s : ℕ) (P : BitString s → BitString n),
        s ≤ c_G * (Nat.clog 2 (n + 2) + Nat.ceil (Real.log (1 / min ε 1)) + 1) ∧
        FoolsAnyOrderGroupPrograms G (genDist P) ε := by
  classical
  have hp : p.Prime := Fact.out
  obtain ⟨k, hcard_nat⟩ := hG.exists_card_eq
  have hcard : Fintype.card G = p ^ k := by rw [← Nat.card_eq_fintype_card]; exact hcard_nat
  let m : ℕ := Fintype.card G
  have hm_pos : 0 < m := Fintype.card_pos
  have hm_r_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  let dG : ℕ := pGroupPolyDeg p k
  let Ddeg : ℕ := (p - 1) * dG
  have hDdeg_pos : 1 ≤ Ddeg := Nat.mul_pos (by have := hp.two_le; omega) (pGroupPolyDeg_pos p k)
  let logCFK : ℕ := Nat.clog 2 (4 * m ^ 2 + 2) + 1
  let logM : ℕ := Nat.clog 2 (m + 2) + 1
  let logP : ℕ := Nat.clog 2 (p + 2) + 1
  -- Pick `c_G` large enough for all explicit arithmetic bounds below.
  let cX : ℕ := 20 * (p * logCFK + 1) * (logM + 10)
  let cY : ℕ := 20 * (logP + 1) * (2 ^ Ddeg * (k * logP + 10) + 10)
  let c_G : ℕ := 2 * cX + Ddeg * cY + 100
  refine ⟨c_G, fun n ε hε => ?_⟩
  let ε' : ℝ := min ε 1
  have hε'_pos : 0 < ε' := lt_min hε zero_lt_one
  have hε'_le1 : ε' ≤ 1 := min_le_right _ _
  have hε'_le : ε' ≤ ε := min_le_left _ _
  let L_n : ℕ := Nat.clog 2 (n + 2)
  let L_ε : ℕ := Nat.ceil (Real.log (1 / ε'))
  have hn_le_pow : (n : ℝ) + 1 ≤ (2 : ℝ) ^ L_n := by
    have h1 : n + 2 ≤ 2 ^ L_n := Nat.le_pow_clog (by decide : 1 < 2) (n + 2)
    have h2 : ((n + 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ L_n := by exact_mod_cast h1
    push_cast at h2; linarith
  have hinv_ε_le : 1 / ε' ≤ (2 : ℝ) ^ (2 * L_ε) := by
    have hge1 : 1 ≤ 1 / ε' := (one_le_div hε'_pos).mpr hε'_le1
    have hmax : max (1 / ε') 1 = 1 / ε' := max_eq_left hge1
    have h := le_two_pow_two_mul_ceil_log (y := 1 / ε')
    rwa [hmax] at h
  -- Step 1: Choose `γ`-biased generator `X` on `BitString n`.
  let kFK : ℕ := p * Nat.ceil (Real.log (4 * (m : ℝ) * ((n : ℝ) + 1) / (ε' / 2)) + 1)
  let γ_target : ℝ := (ε' / 2 / (16 * (m : ℝ) ^ 3 * ((n : ℝ) + 1) *
      (2 * (2 * (m : ℝ) ^ 2)) ^ kFK)) ^ 2
  have hγt_pos : 0 < γ_target := by positivity
  let rX : ℕ := Nat.clog 2 (Nat.ceil ((n : ℝ) / γ_target) + 2)
  have hrX_pos : 1 ≤ rX := Nat.clog_pos (by decide : 1 < 2) (by omega)
  obtain ⟨genX, hgenX_bias⟩ :=
    Cslib.BitString.exists_isSmallBias_uniformOfFintype_map (m := rX) n (by omega : rX ≠ 0)
  have hγX_le : (n : ℝ) / (2 : ℝ) ^ rX ≤ γ_target := by
    have h1 : Nat.ceil ((n : ℝ) / γ_target) + 2 ≤ 2 ^ rX :=
      Nat.le_pow_clog (by decide : 1 < 2) _
    have h2 : (n : ℝ) / γ_target ≤ (Nat.ceil ((n : ℝ) / γ_target) : ℝ) := Nat.le_ceil _
    have h3 : ((Nat.ceil ((n : ℝ) / γ_target) + 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ rX := by
      exact_mod_cast h1
    push_cast at h3
    rw [div_le_iff₀ (by positivity)]
    have := (div_le_iff₀ hγt_pos).mp (h2.trans (by linarith))
    linarith
  -- Bound `rX` cleanly in terms of `L_n` and `L_ε`.
  have hkFK_le : kFK ≤ p * (logM + L_n + L_ε + 5) := by
    dsimp [kFK]
    gcongr
    rw [Nat.ceil_le]
    have hm_le : (m : ℝ) ≤ (2 : ℝ) ^ logM := by
      have h1 : m + 2 ≤ 2 ^ (Nat.clog 2 (m + 2)) := Nat.le_pow_clog (by decide : 1 < 2) _
      have h2 : 2 ^ (Nat.clog 2 (m + 2)) ≤ 2 ^ logM :=
        Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
      have h3 : ((m + 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ logM := by exact_mod_cast h1.trans h2
      push_cast at h3; linarith
    have harg_le : 4 * (m : ℝ) * ((n : ℝ) + 1) / (ε' / 2) ≤
        (2 : ℝ) ^ (logM + L_n + 3) * (1 / ε') := by
      have h8 : 4 * (m : ℝ) * ((n : ℝ) + 1) / (ε' / 2) =
          8 * (m : ℝ) * ((n : ℝ) + 1) * (1 / ε') := by ring
      rw [h8]
      have hpow : (2 : ℝ) ^ (logM + L_n + 3) = 8 * (2 : ℝ) ^ logM * (2 : ℝ) ^ L_n := by
        rw [pow_add, pow_add]; norm_num; ring
      rw [hpow]
      gcongr
    have hlog2_le : Real.log 2 ≤ 1 := by
      have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      calc Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) this
        _ = 1 := Real.log_exp 1
    have hlog_bound : Real.log (4 * (m : ℝ) * ((n : ℝ) + 1) / (ε' / 2)) ≤
        ((logM + L_n + 3 : ℕ) : ℝ) + Real.log (1 / ε') := by
      calc Real.log (4 * (m : ℝ) * ((n : ℝ) + 1) / (ε' / 2))
          ≤ Real.log ((2 : ℝ) ^ (logM + L_n + 3) * (1 / ε')) :=
            Real.log_le_log (by positivity) harg_le
        _ = ((logM + L_n + 3 : ℕ) : ℝ) * Real.log 2 + Real.log (1 / ε') := by
            rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
        _ ≤ ((logM + L_n + 3 : ℕ) : ℝ) * 1 + Real.log (1 / ε') := by
            gcongr
        _ = ((logM + L_n + 3 : ℕ) : ℝ) + Real.log (1 / ε') := by rw [mul_one]
    have hLε : Real.log (1 / ε') ≤ (L_ε : ℝ) := Nat.le_ceil _
    push_cast at hlog_bound ⊢
    linarith
  have hrX_le : rX ≤ cX * (L_n + L_ε + 1) := by
    have hm_le : (m : ℝ) ≤ (2 : ℝ) ^ logM := by
      have h1 : m + 2 ≤ 2 ^ (Nat.clog 2 (m + 2)) := Nat.le_pow_clog (by decide : 1 < 2) _
      have h2 : 2 ^ (Nat.clog 2 (m + 2)) ≤ 2 ^ logM :=
        Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
      have h3 : ((m + 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ logM := by exact_mod_cast h1.trans h2
      push_cast at h3; linarith
    have hCFK_le : 2 * (2 * (m : ℝ) ^ 2) ≤ (2 : ℝ) ^ logCFK := by
      have h1 : 4 * m ^ 2 + 2 ≤ 2 ^ (Nat.clog 2 (4 * m ^ 2 + 2)) :=
        Nat.le_pow_clog (by decide : 1 < 2) _
      have h2 : 2 ^ (Nat.clog 2 (4 * m ^ 2 + 2)) ≤ 2 ^ logCFK :=
        Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
      have h3 : ((4 * m ^ 2 + 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ logCFK := by exact_mod_cast h1.trans h2
      push_cast at h3; linarith
    -- Show `(n : ℝ) / γ_target ≤ 2 ^ B`.
    let B : ℕ := L_n + 2 * (5 + 3 * logM + L_n + kFK * logCFK + 2 * L_ε)
    have hdiv_le : (n : ℝ) / γ_target ≤ (2 : ℝ) ^ B := by
      have hinv_γ : 1 / γ_target =
          (32 * (m : ℝ) ^ 3 * ((n : ℝ) + 1) * (2 * (2 * (m : ℝ) ^ 2)) ^ kFK * (1 / ε')) ^ 2 := by
        dsimp [γ_target]; field_simp; ring
      have hbase_le :
          32 * (m : ℝ) ^ 3 * ((n : ℝ) + 1) * (2 * (2 * (m : ℝ) ^ 2)) ^ kFK * (1 / ε') ≤
          (2 : ℝ) ^ (5 + 3 * logM + L_n + kFK * logCFK + 2 * L_ε) := by
        have hpow : (2 : ℝ) ^ (5 + 3 * logM + L_n + kFK * logCFK + 2 * L_ε) =
            32 * ((2 : ℝ) ^ logM) ^ 3 * (2 : ℝ) ^ L_n * ((2 : ℝ) ^ logCFK) ^ kFK *
              (2 : ℝ) ^ (2 * L_ε) := by
          have h32 : (2 : ℝ) ^ 5 = 32 := by norm_num
          rw [pow_add, pow_add, pow_add, pow_add, h32,
            mul_comm 3 logM, pow_mul, mul_comm kFK logCFK, pow_mul]
        rw [hpow]
        gcongr
      calc (n : ℝ) / γ_target = (n : ℝ) * (1 / γ_target) := by ring
        _ ≤ (2 : ℝ) ^ L_n * ((2 : ℝ) ^ (5 + 3 * logM + L_n + kFK * logCFK + 2 * L_ε)) ^ 2 := by
            rw [hinv_γ]
            have hn_le : (n : ℝ) ≤ (2 : ℝ) ^ L_n := by linarith
            gcongr
        _ = (2 : ℝ) ^ B := by
            dsimp [B]
            rw [← pow_mul, mul_comm _ 2, ← pow_add]
    have hclog := clog_two_ceil_add_two_le hdiv_le
    dsimp [rX, B, cX] at hclog ⊢
    have h1 : kFK * logCFK ≤ p * logCFK * (logM + L_n + L_ε + 5) := by
      calc kFK * logCFK ≤ p * (logM + L_n + L_ε + 5) * logCFK := Nat.mul_le_mul_right _ hkFK_le
        _ = p * logCFK * (logM + L_n + L_ε + 5) := by ring
    set PL := p * logCFK
    set Q := L_n + L_ε + 1
    have h1' : 2 * (kFK * logCFK) ≤ 2 * PL * (logM + 5 + Q) := by
      have : logM + L_n + L_ε + 5 ≤ logM + 5 + Q := by omega
      calc 2 * (kFK * logCFK) ≤ 2 * (PL * (logM + L_n + L_ε + 5)) := Nat.mul_le_mul_left 2 h1
        _ ≤ 2 * (PL * (logM + 5 + Q)) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left PL this)
        _ = 2 * PL * (logM + 5 + Q) := by ring
    have h2 : 2 * PL * (logM + 5 + Q) ≤ 2 * PL * (logM + 10) * Q := by
      have hQ1 : 1 ≤ Q := by omega
      have : logM + 5 + Q ≤ (logM + 10) * Q := by
        have hA : (logM + 10) * Q = logM * Q + 10 * Q := by ring
        have hB : logM ≤ logM * Q := Nat.le_mul_of_pos_right _ hQ1
        omega
      calc 2 * PL * (logM + 5 + Q) ≤ 2 * PL * ((logM + 10) * Q) := Nat.mul_le_mul_left _ this
        _ = 2 * PL * (logM + 10) * Q := by ring
    have h3 : 3 * L_n + 4 * L_ε + 6 * logM + 12 ≤ 12 * (logM + 10) * Q := by
      have hQ1 : 1 ≤ Q := by omega
      have hA : 12 * (logM + 10) * Q = 12 * logM * Q + 120 * Q := by ring
      have hB : 6 * logM ≤ 12 * logM * Q := by
        calc 6 * logM ≤ 12 * logM := by omega
          _ ≤ 12 * logM * Q := Nat.le_mul_of_pos_right _ hQ1
      omega
    have h4 : 2 * PL * (logM + 10) * Q + 12 * (logM + 10) * Q ≤
        20 * (PL + 1) * (logM + 10) * Q := by
      set Z := (logM + 10) * Q
      have hL1 : 2 * PL * (logM + 10) * Q = 2 * (PL * Z) := by dsimp [Z]; ring
      have hL2 : 12 * (logM + 10) * Q = 12 * Z := by dsimp [Z]; ring
      have hR : 20 * (PL + 1) * (logM + 10) * Q = 20 * (PL * Z) + 20 * Z := by dsimp [Z]; ring
      rw [hL1, hL2, hR]; omega
    have hclog' : Nat.clog 2 (Nat.ceil ((n : ℝ) / γ_target) + 2) ≤
        2 * (kFK * logCFK) + (3 * L_n + 4 * L_ε + 6 * logM + 12) := by
      have : L_n + 2 * (5 + 3 * logM + L_n + kFK * logCFK + 2 * L_ε) + 2 =
          2 * (kFK * logCFK) + (3 * L_n + 4 * L_ε + 6 * logM + 12) := by ring
      omega
    exact hclog'.trans ((Nat.add_le_add (h1'.trans h2) h3).trans h4)
  -- Step 2: Choose `δ`-biased generator `Y` over `ZMod p`.
  let δ_target : ℝ := min 1 ((ε' / (4 * Real.sqrt ((p : ℝ) ^ k))) ^ (2 ^ (Ddeg - 1)))
  have hp_r_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hδt_pos : 0 < δ_target := lt_min zero_lt_one (by positivity)
  let rY : ℕ := Nat.clog p (Nat.ceil (2 * (n : ℝ) / δ_target) + 2)
  have hrY_pos : 1 ≤ rY := Nat.clog_pos hp.one_lt (by omega)
  let sY : ℕ := Nat.clog 2 (Nat.ceil (2 * (p : ℝ) ^ (2 * rY) / δ_target) + 2)
  have hsY_pos : 1 ≤ sY := Nat.clog_pos (by decide : 1 < 2) (by omega)
  have hp_le_sY : p ^ (2 * rY) ≤ 2 ^ sY := by
    have h1 : Nat.ceil (2 * (p : ℝ) ^ (2 * rY) / δ_target) + 2 ≤ 2 ^ sY :=
      Nat.le_pow_clog (by decide : 1 < 2) _
    have hδt_le1 : δ_target ≤ 1 := min_le_left _ _
    have h2 : ((p ^ (2 * rY) : ℕ) : ℝ) ≤ 2 * (p : ℝ) ^ (2 * rY) / δ_target := by
      rw [Nat.cast_pow, le_div_iff₀ hδt_pos]
      have hpos : (0 : ℝ) ≤ (p : ℝ) ^ (2 * rY) := by positivity
      nlinarith
    have h3 : p ^ (2 * rY) ≤ Nat.ceil (2 * (p : ℝ) ^ (2 * rY) / δ_target) := by
      have := Nat.le_ceil (2 * (p : ℝ) ^ (2 * rY) / δ_target)
      exact_mod_cast h2.trans this
    omega
  obtain ⟨genY, hgenY_bias⟩ :=
    exists_smallBiasModP_generator (p := p) n rY sY hrY_pos hp_le_sY
  have hδY_le : (n : ℝ) / (p : ℝ) ^ rY + (p : ℝ) ^ (2 * rY) / (2 : ℝ) ^ sY ≤ δ_target := by
    have h1 : (n : ℝ) / (p : ℝ) ^ rY ≤ δ_target / 2 := by
      have ha : Nat.ceil (2 * (n : ℝ) / δ_target) + 2 ≤ p ^ rY :=
        Nat.le_pow_clog hp.one_lt _
      have hb : 2 * (n : ℝ) / δ_target ≤ (Nat.ceil (2 * (n : ℝ) / δ_target) : ℝ) := Nat.le_ceil _
      have hc : ((Nat.ceil (2 * (n : ℝ) / δ_target) + 2 : ℕ) : ℝ) ≤ (p : ℝ) ^ rY := by
        exact_mod_cast ha
      push_cast at hc
      rw [div_le_iff₀ (by positivity)]
      have hd := (div_le_iff₀ hδt_pos).mp (hb.trans (by linarith))
      linarith
    have h2 : (p : ℝ) ^ (2 * rY) / (2 : ℝ) ^ sY ≤ δ_target / 2 := by
      have ha : Nat.ceil (2 * (p : ℝ) ^ (2 * rY) / δ_target) + 2 ≤ 2 ^ sY :=
        Nat.le_pow_clog (by decide : 1 < 2) _
      have hb : 2 * (p : ℝ) ^ (2 * rY) / δ_target ≤
          (Nat.ceil (2 * (p : ℝ) ^ (2 * rY) / δ_target) : ℝ) := Nat.le_ceil _
      have hc : ((Nat.ceil (2 * (p : ℝ) ^ (2 * rY) / δ_target) + 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ sY := by
        exact_mod_cast ha
      push_cast at hc
      rw [div_le_iff₀ (by positivity)]
      have hd := (div_le_iff₀ hδt_pos).mp (hb.trans (by linarith))
      linarith
    linarith
  -- Bound `sY` cleanly in terms of `L_n` and `L_ε`.
  have hsY_le : sY ≤ cY * (L_n + L_ε + 1) := by
    have hp_le : (p : ℝ) ≤ (2 : ℝ) ^ logP := by
      have h1 : p + 2 ≤ 2 ^ (Nat.clog 2 (p + 2)) := Nat.le_pow_clog (by decide : 1 < 2) _
      have h2 : 2 ^ (Nat.clog 2 (p + 2)) ≤ 2 ^ logP :=
        Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
      have h3 : ((p + 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ logP := by exact_mod_cast h1.trans h2
      push_cast at h3; linarith
    have hinv_δ : 1 / δ_target ≤ (2 : ℝ) ^ (2 ^ (Ddeg - 1) * (2 + k * logP + 2 * L_ε)) := by
      have hsqrt_le : Real.sqrt ((p : ℝ) ^ k) ≤ (2 : ℝ) ^ (k * logP) := by
        have h1 : (p : ℝ) ^ k ≤ ((2 : ℝ) ^ logP) ^ k := pow_le_pow_left₀ hp_r_pos.le hp_le k
        calc Real.sqrt ((p : ℝ) ^ k) ≤ (p : ℝ) ^ k := by
              have hge1 : (1 : ℝ) ≤ (p : ℝ) ^ k := one_le_pow₀ (by exact_mod_cast hp.one_le)
              exact Real.sqrt_le_iff.mpr ⟨by positivity, by
                rw [sq]; exact le_mul_of_one_le_left (by positivity) hge1⟩
          _ ≤ ((2 : ℝ) ^ logP) ^ k := h1
          _ = (2 : ℝ) ^ (k * logP) := by rw [← pow_mul, mul_comm]
      have hratio : 4 * Real.sqrt ((p : ℝ) ^ k) / ε' ≤ (2 : ℝ) ^ (2 + k * logP + 2 * L_ε) := by
        have hpow : (2 : ℝ) ^ (2 + k * logP + 2 * L_ε) =
            4 * (2 : ℝ) ^ (k * logP) * (2 : ℝ) ^ (2 * L_ε) := by
          simp only [pow_add]; norm_num
        rw [hpow, div_eq_mul_one_div]
        gcongr
      have hterm2 : (4 * Real.sqrt ((p : ℝ) ^ k) / ε') ^ (2 ^ (Ddeg - 1)) ≤
          (2 : ℝ) ^ (2 ^ (Ddeg - 1) * (2 + k * logP + 2 * L_ε)) := by
        calc (4 * Real.sqrt ((p : ℝ) ^ k) / ε') ^ (2 ^ (Ddeg - 1))
            ≤ ((2 : ℝ) ^ (2 + k * logP + 2 * L_ε)) ^ (2 ^ (Ddeg - 1)) :=
              pow_le_pow_left₀ (by positivity) hratio _
          _ = (2 : ℝ) ^ (2 ^ (Ddeg - 1) * (2 + k * logP + 2 * L_ε)) := by
              rw [← pow_mul, mul_comm]
      dsimp [δ_target]
      rw [one_div, inv_le_comm₀ (lt_min zero_lt_one (by positivity)) (by positivity)]
      rw [le_min_iff]
      refine ⟨?_, ?_⟩
      · exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
      · have hrew : (ε' / (4 * Real.sqrt ((p : ℝ) ^ k))) ^ (2 ^ (Ddeg - 1)) =
            1 / (4 * Real.sqrt ((p : ℝ) ^ k) / ε') ^ (2 ^ (Ddeg - 1)) := by
          rw [one_div, ← inv_pow, inv_div]
        rw [← one_div, hrew]
        exact one_div_le_one_div_of_le (by positivity) hterm2
    let Bδ : ℕ := 2 ^ (Ddeg - 1) * (2 + k * logP + 2 * L_ε)
    have hrY_le : rY ≤ L_n + Bδ + 3 := by
      have hclog_le : rY ≤ Nat.clog 2 (Nat.ceil (2 * (n : ℝ) / δ_target) + 2) :=
        Nat.clog_anti_left (by decide) hp.two_le
      have harg : 2 * (n : ℝ) / δ_target ≤ (2 : ℝ) ^ (1 + L_n + Bδ) := by
        rw [pow_add, pow_add, pow_one]
        have hn_le : (n : ℝ) ≤ (2 : ℝ) ^ L_n := by linarith
        have hrew : 2 * (n : ℝ) / δ_target = 2 * (n : ℝ) * (1 / δ_target) := by ring
        rw [hrew]
        gcongr
      exact hclog_le.trans ((clog_two_ceil_add_two_le harg).trans (by omega))
    have hsY_bound : sY ≤ 1 + 2 * rY * logP + Bδ + 2 := by
      have harg : 2 * (p : ℝ) ^ (2 * rY) / δ_target ≤ (2 : ℝ) ^ (1 + 2 * rY * logP + Bδ) := by
        have hpow : (2 : ℝ) ^ (1 + 2 * rY * logP + Bδ) =
            2 * ((2 : ℝ) ^ logP) ^ (2 * rY) * (2 : ℝ) ^ Bδ := by
          rw [pow_add, pow_add, pow_one, mul_comm (2 * rY) logP, pow_mul]
        have hrew : 2 * (p : ℝ) ^ (2 * rY) / δ_target =
            2 * (p : ℝ) ^ (2 * rY) * (1 / δ_target) := by ring
        rw [hpow, hrew]
        gcongr
      exact clog_two_ceil_add_two_le harg
    have hpow_le : 2 ^ (Ddeg - 1) ≤ 2 ^ Ddeg := Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
    have hBδ_le : Bδ ≤ 2 ^ Ddeg * (k * logP + 10) * (L_n + L_ε + 1) := by
      dsimp [Bδ]
      calc 2 ^ (Ddeg - 1) * (2 + k * logP + 2 * L_ε)
          ≤ 2 ^ Ddeg * ((k * logP + 10) * (L_n + L_ε + 1)) := by
            refine Nat.mul_le_mul hpow_le ?_
            have h1 : (k * logP + 10) * (L_n + L_ε + 1) =
                (k * logP + 10) * L_n + (k * logP + 10) * L_ε + k * logP + 10 := by ring
            have h2 : 2 * L_ε ≤ (k * logP + 10) * L_ε := Nat.mul_le_mul_right L_ε (by omega)
            omega
        _ = 2 ^ Ddeg * (k * logP + 10) * (L_n + L_ε + 1) := by ring
    have hrY_le' : rY ≤ (2 ^ Ddeg * (k * logP + 10) + 4) * (L_n + L_ε + 1) := by
      have h1 : L_n + 3 ≤ 4 * (L_n + L_ε + 1) := by omega
      calc rY ≤ L_n + Bδ + 3 := hrY_le
        _ ≤ 2 ^ Ddeg * (k * logP + 10) * (L_n + L_ε + 1) + 4 * (L_n + L_ε + 1) := by omega
        _ = (2 ^ Ddeg * (k * logP + 10) + 4) * (L_n + L_ε + 1) := by ring
    dsimp [cY]
    set A := 2 ^ Ddeg * (k * logP + 10)
    set Q := L_n + L_ε + 1
    have hQ : 1 ≤ Q := by omega
    have h1 : 2 * rY * logP ≤ 2 * (A + 4) * Q * logP := by
      have h1a : 2 * rY ≤ 2 * (A + 4) * Q := by
        calc 2 * rY ≤ 2 * ((A + 4) * Q) := Nat.mul_le_mul_left 2 hrY_le'
          _ = 2 * (A + 4) * Q := by ring
      exact Nat.mul_le_mul_right logP h1a
    have h2 : 2 * (A + 4) * Q * logP + A * Q + 3 ≤ 20 * (logP + 1) * (A + 10) * Q := by
      set AQ := A * Q
      set QL := Q * logP
      set AQL := A * Q * logP
      have hexp : 20 * (logP + 1) * (A + 10) * Q =
          20 * AQL + 200 * QL + 20 * AQ + 200 * Q := by dsimp [AQ, QL, AQL]; ring
      have hlhs : 2 * (A + 4) * Q * logP + A * Q + 3 =
          2 * AQL + 8 * QL + AQ + 3 := by dsimp [AQ, QL, AQL]; ring
      rw [hexp, hlhs]; omega
    have hsY' : sY ≤ 2 * (A + 4) * Q * logP + A * Q + 3 := by
      have : Bδ ≤ A * Q := hBδ_le
      omega
    exact hsY'.trans h2
  -- Assemble the combined generator `P = genX ⊕ projModPToBits (∑ genY)`.
  let s : ℕ := 2 * rX + Ddeg * sY
  let splitSeed (u : BitString s) : BitString (2 * rX) × (Fin Ddeg → BitString sY) :=
    (fun i => u ⟨i.1, by omega⟩,
     fun t i => u ⟨2 * rX + t.1 * sY + i.1, by
       have h1 : t.1 * sY + i.1 < (t.1 + 1) * sY := by
         rw [Nat.add_mul, one_mul]; exact Nat.add_lt_add_left i.2 _
       have h2 : (t.1 + 1) * sY ≤ Ddeg * sY := Nat.mul_le_mul_right sY (Nat.succ_le_of_lt t.2)
       omega⟩)
  let P : BitString s → BitString n := fun u =>
    let (uX, uYs) := splitSeed u
    bitXor (genX uX) (projModPToBits (∑ t : Fin Ddeg, genY (uYs t)))
  have hP_dist : genDist P =
      pmfXor ((uniformBits (2 * rX)).map genX)
        ((pmfSumModP Ddeg ((uniformBits sY).map genY)).map projModPToBits) := by
    let eSplit : BitString s ≃ BitString (2 * rX) × (Fin Ddeg → BitString sY) :=
      { toFun := splitSeed
        invFun := fun ⟨uX, uYs⟩ idx =>
          if h : idx.1 < 2 * rX then uX ⟨idx.1, h⟩
          else
            let rem := idx.1 - 2 * rX
            uYs ⟨rem / sY, by rw [Nat.div_lt_iff_lt_mul hsY_pos]; omega⟩
              ⟨rem % sY, Nat.mod_lt _ hsY_pos⟩
        left_inv := fun u => by
          funext idx
          by_cases h : idx.1 < 2 * rX
          · simp [splitSeed, h]
          · simp only [splitSeed, h, ↓reduceDIte]
            congr 1; apply Fin.ext; dsimp only
            have hdm := Nat.div_add_mod (idx.1 - 2 * rX) sY
            have : (idx.1 - 2 * rX) / sY * sY + (idx.1 - 2 * rX) % sY = idx.1 - 2 * rX := by
              linarith
            omega
        right_inv := fun ⟨uX, uYs⟩ => by
          apply Prod.ext
          · funext i; simp [splitSeed, i.2]
          · funext t i
            have hnot : ¬ (2 * rX + t.1 * sY + i.1 < 2 * rX) := by omega
            simp only [splitSeed, hnot, ↓reduceDIte]
            have hrem : 2 * rX + t.1 * sY + i.1 - 2 * rX = t.1 * sY + i.1 := by omega
            have hdiv : (t.1 * sY + i.1) / sY = t.1 := by
              rw [mul_comm, Nat.mul_add_div hsY_pos, Nat.div_eq_of_lt i.2, add_zero]
            have hmod : (t.1 * sY + i.1) % sY = i.1 := by
              rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt i.2]
            congr 1 <;> ext <;> simp [hrem, hdiv, hmod] }
    rw [pmfSumModP_map_uniform]
    have hmap_proj : ((PMF.uniformOfFintype (Fin Ddeg → BitString sY)).map
        fun uYs => ∑ t : Fin Ddeg, genY (uYs t)).map projModPToBits =
        (PMF.uniformOfFintype (Fin Ddeg → BitString sY)).map
          fun uYs => projModPToBits (∑ t : Fin Ddeg, genY (uYs t)) := by
      rw [PMF.map_comp]; rfl
    rw [hmap_proj, pmfXor_eq_bind, PMF.bind_map]
    ext z
    simp only [genDist_eq_map, PMF.bind_apply, PMF.map_comp, PMF.map_apply,
      uniformBits_eq_uniformOfFintype,
      PMF.uniformOfFintype_apply, tsum_fintype, Function.comp_apply]
    have hcard_s : (Fintype.card (BitString s) : ENNReal) =
        (Fintype.card (BitString (2 * rX)) : ENNReal) *
          (Fintype.card (Fin Ddeg → BitString sY) : ENNReal) := by
      have := Fintype.card_congr eSplit
      rw [Fintype.card_prod] at this
      exact_mod_cast this
    rw [hcard_s, ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (ENNReal.natCast_ne_top _))]
    simp_rw [Finset.mul_sum]
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv eSplit _ _ fun u => ?_
    simp only [P, eSplit, Equiv.coe_fn_mk, mul_ite, mul_zero]
  refine ⟨s, P, ?_, ?_⟩
  · -- Seed length bound `s ≤ c_G * (L_n + L_ε + 1)`
    dsimp [s, c_G]
    nlinarith [hrX_le, hsY_le]
  · -- Fooling every any-order length-`n` group program over `G`!
    intro prog π
    let B := BlockProduct.ofGroupProgram prog π
    have hconst : ∀ a, B.spillPrefix a = 1 ∧ ∀ i, B.spillAfter i a = 1 :=
      fun _ => ⟨rfl, fun _ => rfl⟩
    have hδ_eval : 2 * Real.sqrt ((p : ℝ) ^ k) *
        δ_target ^ ((2 : ℝ) ^ (-(((p - 1) * dG - 1 : ℕ) : ℤ))) ≤ ε' / 2 := by
      have h1 : δ_target ≤ (ε' / (4 * Real.sqrt ((p : ℝ) ^ k))) ^ (2 ^ (Ddeg - 1)) :=
        min_le_right _ _
      have hexp_pos : (0 : ℝ) < (2 : ℝ) ^ (-(((p - 1) * dG - 1 : ℕ) : ℤ)) := by positivity
      have hpow_le :
          δ_target ^ ((2 : ℝ) ^ (-(((p - 1) * dG - 1 : ℕ) : ℤ))) ≤
          ((ε' / (4 * Real.sqrt ((p : ℝ) ^ k))) ^ (2 ^ (Ddeg - 1))) ^
            ((2 : ℝ) ^ (-(((p - 1) * dG - 1 : ℕ) : ℤ))) :=
        Real.rpow_le_rpow hδt_pos.le h1 hexp_pos.le
      have hcancel :
          ((ε' / (4 * Real.sqrt ((p : ℝ) ^ k))) ^ (2 ^ (Ddeg - 1))) ^
            ((2 : ℝ) ^ (-(((p - 1) * dG - 1 : ℕ) : ℤ))) =
          ε' / (4 * Real.sqrt ((p : ℝ) ^ k)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        have hmul : ((2 ^ (Ddeg - 1) : ℕ) : ℝ) * (2 : ℝ) ^ (-(((p - 1) * dG - 1 : ℕ) : ℤ)) = 1 := by
          dsimp [Ddeg]
          rw [Nat.cast_pow, Nat.cast_ofNat, zpow_neg, zpow_natCast]
          exact mul_inv_cancel₀ (by positivity)
        rw [hmul, Real.rpow_one]
      rw [hcancel] at hpow_le
      calc 2 * Real.sqrt ((p : ℝ) ^ k) *
              δ_target ^ ((2 : ℝ) ^ (-(((p - 1) * dG - 1 : ℕ) : ℤ)))
          ≤ 2 * Real.sqrt ((p : ℝ) ^ k) * (ε' / (4 * Real.sqrt ((p : ℝ) ^ k))) := by gcongr
        _ = ε' / 2 := by
            have hsq : Real.sqrt ((p : ℝ) ^ k) ≠ 0 := by positivity
            field_simp; ring
    have hγX_le' : ((n - 1 : ℕ) : ℝ) / (2 : ℝ) ^ rX ≤ γ_target := by
      have hsub : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
      exact (div_le_div_of_nonneg_right hsub (by positivity)).trans hγX_le
    have hgenY_target : IsSmallBiasModP δ_target ((uniformBits sY).map genY) :=
      fun a ha => (hgenY_bias a ha).trans hδY_le
    have hfools := pGroup_xor_poly_fools_spillFree (p := p) (G := G) hcard n n hε'_pos
      hδt_pos.le (min_le_left _ _)
      (hgenX_bias.mono hγX_le') hgenY_target le_rfl hδ_eval B hconst
    have hBeval : B.eval = prog.evalOrder π := funext (BlockProduct.eval_ofGroupProgram prog π)
    rw [hP_dist]
    have hle : dist ((pmfXor ((uniformBits (2 * rX)).map genX)
        ((pmfSumModP Ddeg ((uniformBits sY).map genY)).map projModPToBits)).map (prog.evalOrder π))
        ((uniformBits n).map (prog.evalOrder π)) ≤ ε' := by
      simpa [foolsFn_iff, hBeval, uniformBits_eq_uniformOfFintype, Ddeg, dG] using hfools
    exact hle.trans hε'_le


end Papers.arxiv_2506_01832
