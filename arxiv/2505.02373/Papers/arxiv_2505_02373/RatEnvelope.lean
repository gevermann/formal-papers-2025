module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Byeonguk Kang, Hwi Kim, Hee-Kap Ahn,
   "Guarding Terrains with Guards on a Line", arXiv:2505.02373,
   https://arxiv.org/abs/2505.02373. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2505_02373.DavenportSchinzel

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# Divide-and-Conquer Lower and Upper Envelopes of Bounded-Degree Rational Functions

This file formalizes the $O((i + j) \lambda_{i+j}(m) \log m)$ divide-and-conquer lower and upper
envelope algorithm for $m$ rational functions in $\Pi_{i, j}$ (`main.tex:908-911`,
Sharir–Agarwal 1995), proved unconditionally under standard Lean axioms.

## Main definitions

- `Papers.arxiv_2505_02373.RatEnvPiece`: a single piece `(start, idx, fn)` of a piecewise
  rational envelope.
- `Papers.arxiv_2505_02373.ValidRatLowerEnv`: reduced lower-envelope invariant on `(a, b)`
  guaranteeing exact minimality and Davenport–Schinzel length $\le \lambda_{i+j}(m)$.
- `Papers.arxiv_2505_02373.computeRatLowerEnvM`, `computeRatUpperEnvM`: divide-and-conquer
  rational lower/upper envelope algorithms in `TimeM ℕ`.

## Main results

- `Papers.arxiv_2505_02373.validRatLowerEnv_length_le_lambda`: every reduced lower envelope of
  $m$ functions in $\Pi_{i, j}$ has at most $\lambda_{i+j}(m)$ pieces.
- `Papers.arxiv_2505_02373.computeRatLowerEnvM_spec`, `computeRatLowerEnvM_time`: exactness
  and $O((i + j) \lambda_{i+j}(m) \log m)$ tick bound.
- `Papers.arxiv_2505_02373.computeRatUpperEnvM_spec`, `computeRatUpperEnvM_time`: exactness
  and $O((i + j) \lambda_{i+j}(m) \log m)$ tick bound for upper envelopes.
-/

public section

namespace Papers.arxiv_2505_02373

open Cslib.Algorithms.Lean Cslib.Algorithms.Lean.TimeM Polynomial Filter Topology

/-- A single piece of a piecewise rational envelope on `(start, nextStart)`. -/
structure RatEnvPiece (i j : ℕ) where
  /-- Left endpoint of the piece's open interval. -/
  start : ℝ
  /-- Distinct identifier of the active function in the input family. -/
  idx : ℕ
  /-- Active rational function in $\Pi_{i, j}$. -/
  fn : RatFuncDeg i j

/-- Right endpoint of piece `t` in envelope `env` with overall upper bound `b`. -/
def pieceEnd {i j : ℕ} (env : List (RatEnvPiece i j)) (b : WithTop ℝ) (t : ℕ) : WithTop ℝ :=
  if ht : t + 1 < env.length then (env[t + 1].start : WithTop ℝ) else b

/-- A reduced valid lower envelope of indexed rational functions `fam` on `(a, b)`:
1. `env` is nonempty and begins at `a`;
2. piece breakpoints are strictly increasing and strictly below `b`;
3. adjacent pieces have distinct indices (reduced);
4. every piece comes from `fam`;
5. on every open piece `(env[t].start, pieceEnd env b t)`, `env[t].fn` attains the pointwise
   minimum over `fam`;
6. tie-breaking consistency: if a family member `q` has identical rational function
   (`env[t].fn.diffPoly q.2 = 0`), then `env[t].idx ≤ q.1`. -/
def ValidRatLowerEnv {i j : ℕ} (a : ℝ) (b : WithTop ℝ) (fam : List (ℕ × RatFuncDeg i j))
    (env : List (RatEnvPiece i j)) : Prop :=
  ∃ hne : env ≠ [],
    (env[0]'(List.length_pos_of_ne_nil hne)).start = a ∧
    (∀ t (ht : t + 1 < env.length), env[t].start < env[t + 1].start) ∧
    (∀ p ∈ env, (p.start : WithTop ℝ) < b) ∧
    (∀ t (ht : t + 1 < env.length), env[t].idx ≠ env[t + 1].idx) ∧
    (∀ p ∈ env, (p.idx, p.fn) ∈ fam) ∧
    (∀ (t : ℕ) (ht : t < env.length),
      (∀ h : ℝ, env[t].start < h → (h : WithTop ℝ) < pieceEnd env b t →
        ∀ q ∈ fam, env[t].fn.eval h ≤ q.2.eval h) ∧
      (∀ q ∈ fam, env[t].fn.diffPoly q.2 = 0 → env[t].idx ≤ q.1))

/-- Every valid rational lower envelope is nonempty. -/
theorem validRatLowerEnv_ne_nil {i j : ℕ} {a : ℝ} {b : WithTop ℝ}
    {fam : List (ℕ × RatFuncDeg i j)} {env : List (RatEnvPiece i j)}
    (h : ValidRatLowerEnv a b fam env) : env ≠ [] := h.1

/-- Every open interval `(u, v)` (`u < v`) contains a point where a nonzero polynomial `P` does
not vanish. -/
private lemma exists_mem_Ioo_eval_ne_zero {P : Polynomial ℝ} (hP : P ≠ 0) {u : ℝ} {v : WithTop ℝ}
    (huv : (u : WithTop ℝ) < v) :
    ∃ h : ℝ, u < h ∧ (h : WithTop ℝ) < v ∧ P.eval h ≠ 0 := by
  let m := intervalMid u v
  have ⟨hm1, hm2⟩ := intervalMid_spec huv
  -- Consider the sequence `x k = u + (m - u) / (k + 1)` inside `(u, m]`
  let x : ℕ → ℝ := fun k => u + (m - u) / ((k : ℝ) + 1)
  have hx_inj : Function.Injective x := by
    intro k₁ k₂ heq
    have h1 : (m - u) / ((k₁ : ℝ) + 1) = (m - u) / ((k₂ : ℝ) + 1) := by dsimp [x] at heq; linarith
    have hmu : m - u ≠ 0 := (sub_pos.mpr hm1).ne'
    have hinv : ((k₁ : ℝ) + 1)⁻¹ = ((k₂ : ℝ) + 1)⁻¹ :=
      mul_left_cancel₀ hmu (by simpa [div_eq_mul_inv] using h1)
    have hnat : (k₁ : ℝ) + 1 = (k₂ : ℝ) + 1 := inv_injective hinv
    exact Nat.cast_injective (by linarith : (k₁ : ℝ) = (k₂ : ℝ))
  have hx_in : ∀ k : ℕ, u < x k ∧ (x k : WithTop ℝ) < v := fun k => by
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have h1 : 0 < (m - u) / ((k : ℝ) + 1) := div_pos (sub_pos.mpr hm1) hk_pos
    have h2 : (m - u) / ((k : ℝ) + 1) ≤ m - u :=
      div_le_self (sub_pos.mpr hm1).le (by linarith [Nat.cast_nonneg (α := ℝ) k])
    exact ⟨by dsimp [x]; linarith, (WithTop.coe_le_coe.mpr (by dsimp [x]; linarith)).trans_lt hm2⟩
  by_contra hall
  push Not at hall
  have hsub : Set.range x ⊆ (P.roots.toFinset : Set ℝ) := by
    rintro _ ⟨k, rfl⟩
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP,
      Polynomial.IsRoot.def]
    exact hall (x k) (hx_in k).1 (hx_in k).2
  have hinf : (Set.range x).Infinite := Set.infinite_range_of_injective hx_inj
  exact hinf ((P.roots.toFinset.finite_toSet).subset hsub)

/-- Every valid reduced lower envelope of `fam` (with distinct `.1` indices and positive
denominators on `(a, b)`) has length at most $\lambda_{i+j}(\text{fam.length})$. -/
theorem validRatLowerEnv_length_le_lambda {i j : ℕ} {a : ℝ} {b : WithTop ℝ}
    {fam : List (ℕ × RatFuncDeg i j)} {env : List (RatEnvPiece i j)}
    (hpos : ∀ q ∈ fam, q.2.PosOn a b)
    (hnodup : (fam.map Prod.fst).Nodup)
    (hval : ValidRatLowerEnv a b fam env) :
    env.length ≤ davenportSchinzel (i + j) fam.length := by
  obtain ⟨hne, hstart0, hinc, hltb, hred, hmem_fam, hmin⟩ := hval
  have hstart_ge : ∀ (t : ℕ) (ht : t < env.length), a ≤ env[t].start := by
    intro t
    induction t with
    | zero => intro _; rw [hstart0]
    | succ t ih =>
      intro ht
      exact (ih (by omega)).trans (hinc t ht).le
  have hstart_mono : ∀ {t₁ t₂ : ℕ} (h1 : t₁ < env.length) (h2 : t₂ < env.length),
      t₁ < t₂ → env[t₁].start < env[t₂].start := by
    intro t₁ t₂ h1 h2 hlt
    induction t₂ with
    | zero => omega
    | succ t₂ ih =>
      rcases (show t₁ ≤ t₂ by omega).eq_or_lt with rfl | hlt'
      · exact hinc t₁ h2
      · exact (ih (by omega) hlt').trans (hinc t₂ h2)
  have hend_gt : ∀ (t : ℕ) (ht : t < env.length),
    (env[t].start : WithTop ℝ) < pieceEnd env b t := by
    intro t ht
    unfold pieceEnd
    split_ifs with h1
    · exact WithTop.coe_lt_coe.mpr (hinc t h1)
    · exact hltb env[t] (List.getElem_mem ht)
  -- Map each piece `env[t]` to its unique position in `Fin fam.length`
  have hex_pos : ∀ p ∈ env, ∃ k : Fin fam.length, fam[k.val] = (p.idx, p.fn) := fun p hp => by
    obtain ⟨k, hk, heq⟩ := List.getElem_of_mem (hmem_fam p hp)
    exact ⟨⟨k, hk⟩, heq⟩
  let w : List (Fin fam.length) :=
    List.ofFn (fun t : Fin env.length => (hex_pos env[t.val] (List.getElem_mem t.isLt)).choose)
  have hw_len : w.length = env.length := List.length_ofFn
  have hw_get : ∀ (t : ℕ) (ht : t < env.length),
      fam[(w[t]'(hw_len.symm ▸ ht)).val] = (env[t].idx, env[t].fn) := fun t ht => by
    simp only [w, List.getElem_ofFn]
    exact (hex_pos env[t] (List.getElem_mem ht)).choose_spec
  suffices hds : IsDavenportSchinzelSeq fam.length (i + j) w by
    rw [← hw_len]
    exact isDavenportSchinzelSeq_length_le_lambda hds
  refine isDavenportSchinzelSeq_of (fun t ht => ?_) (fun α β hαβ idx hmono halt => ?_)
  · have ht' : t + 1 < env.length := by omega
    intro heq
    have h1 := congrArg Prod.fst (hw_get t (by omega))
    have h2 := congrArg Prod.fst (hw_get (t + 1) ht')
    have hval : fam[(w[t]'(by omega)).val] = fam[(w[t + 1]'ht).val] := by
      congr 1; exact congrArg Fin.val heq
    exact hred t ht' (h1.symm.trans ((congrArg Prod.fst hval).trans h2))
  · set qα := fam[α.val]
    set qβ := fam[β.val]
    have hqα_mem : qα ∈ fam := List.getElem_mem α.isLt
    have hqβ_mem : qβ ∈ fam := List.getElem_mem β.isLt
    have hidx_ne : qα.1 ≠ qβ.1 := by
      intro heq
      have h1 : (fam.map Prod.fst)[α.val]'(by simp) = (fam.map Prod.fst)[β.val]'(by simp) := by
        simpa [qα, qβ] using heq
      exact hαβ (Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp h1))
    set P := qα.2.diffPoly qβ.2
    have hrt_lt : ∀ t : Fin (i + j + 2), (idx t).val < env.length := fun t => by
      have := (idx t).isLt; omega
    have hpiece_eq : ∀ t : Fin (i + j + 2),
        (env[(idx t).val]'(hrt_lt t)).idx = (if t.val % 2 = 0 then qα.1 else qβ.1) ∧
        (env[(idx t).val]'(hrt_lt t)).fn = (if t.val % 2 = 0 then qα.2 else qβ.2) := fun t => by
      have ht := halt t
      have hs := hw_get (idx t).val (hrt_lt t)
      have heq_f : fam[(w[(idx t).val]'(by omega)).val] =
          fam[(if t.val % 2 = 0 then α else β).val] := by
        congr 1; exact congrArg Fin.val ht
      rw [heq_f] at hs
      split_ifs at hs ⊢
      · exact ⟨(congrArg Prod.fst hs).symm, (congrArg Prod.snd hs).symm⟩
      · exact ⟨(congrArg Prod.fst hs).symm, (congrArg Prod.snd hs).symm⟩
    have hP_ne : P ≠ 0 := by
      intro hP0
      have h0 := hpiece_eq ⟨0, by omega⟩
      have h1 := hpiece_eq ⟨1, by omega⟩
      simp only [Nat.zero_mod, ↓reduceIte, show ¬ (1 : ℕ) % 2 = 0 by omega] at h0 h1
      have hle1 : qα.1 ≤ qβ.1 := by
        have := (hmin (idx ⟨0, by omega⟩).val (hrt_lt _)).2 qβ hqβ_mem
        rw [h0.1, h0.2] at this
        exact this hP0
      have hle2 : qβ.1 ≤ qα.1 := by
        have hP0' : qβ.2.diffPoly qα.2 = 0 := by
          rw [RatFuncDeg.diffPoly_skew, show qα.2.diffPoly qβ.2 = P from rfl, hP0, neg_zero]
        have := (hmin (idx ⟨1, by omega⟩).val (hrt_lt _)).2 qα hqα_mem
        rw [h1.1, h1.2] at this
        exact this hP0'
      exact hidx_ne (le_antisymm hle1 hle2)
    -- Pick a non-root interior sample point `hs t` in each piece `idx t`
    have hex_samp : ∀ t : Fin (i + j + 2), ∃ h : ℝ,
        (env[(idx t).val]'(hrt_lt t)).start < h ∧
        (h : WithTop ℝ) < pieceEnd env b (idx t).val ∧
        P.eval h ≠ 0 := fun t =>
      exists_mem_Ioo_eval_ne_zero hP_ne (hend_gt (idx t).val (hrt_lt t))
    let hs : Fin (i + j + 2) → ℝ := fun t => (hex_samp t).choose
    have hs_spec : ∀ t, (env[(idx t).val]'(hrt_lt t)).start < hs t ∧
        (hs t : WithTop ℝ) < pieceEnd env b (idx t).val ∧ P.eval (hs t) ≠ 0 := fun t =>
      (hex_samp t).choose_spec
    have hs_in_ab : ∀ t, a < hs t ∧ (hs t : WithTop ℝ) < b := fun t => by
      refine ⟨(hstart_ge _ (hrt_lt t)).trans_lt (hs_spec t).1, ?_⟩
      have h2 := (hs_spec t).2.1
      unfold pieceEnd at h2
      split_ifs at h2 with hnext
      · exact h2.trans (hltb _ (List.getElem_mem hnext))
      · exact h2
    have hs_mono : StrictMono hs := by
      intro t₁ t₂ ht
      have hlt_idx : (idx t₁).val < (idx t₂).val := hmono ht
      have hnext : (idx t₁).val + 1 < env.length := by have := hrt_lt t₂; omega
      have h1 : (hs t₁ : WithTop ℝ) < (env[(idx t₁).val + 1]'hnext).start := by
        have h2 := (hs_spec t₁).2.1
        unfold pieceEnd at h2
        simpa [hnext] using h2
      have h1' : hs t₁ < (env[(idx t₁).val + 1]'hnext).start := WithTop.coe_lt_coe.mp h1
      have h2 : (env[(idx t₁).val + 1]'hnext).start ≤ (env[(idx t₂).val]'(hrt_lt t₂)).start := by
        rcases (show (idx t₁).val + 1 ≤ (idx t₂).val by omega).eq_or_lt with heq | hlt2
        · exact le_of_eq (by simp only [heq])
        · exact (hstart_mono hnext (hrt_lt t₂) hlt2).le
      exact h1'.trans_le (h2.trans (hs_spec t₂).1.le)
    have hs_sign : ∀ t : Fin (i + j + 2),
        (t.val % 2 = 0 → P.eval (hs t) < 0) ∧ (t.val % 2 ≠ 0 → 0 < P.eval (hs t)) := fun t => by
      have hpe := hpiece_eq t
      have ⟨h1, h2, hne0⟩ := hs_spec t
      have ⟨ha, hb⟩ := hs_in_ab t
      constructor
      · intro hev
        simp only [hev, ↓reduceIte] at hpe
        have hle := (hmin (idx t).val (hrt_lt t)).1 (hs t) h1 h2 qβ hqβ_mem
        rw [hpe.2, RatFuncDeg.le_iff_diffPoly_nonpos (hpos qα hqα_mem)
          (hpos qβ hqβ_mem) ha hb] at hle
        exact lt_of_le_of_ne hle hne0
      · intro hodd
        simp only [hodd, ↓reduceIte] at hpe
        have hle := (hmin (idx t).val (hrt_lt t)).1 (hs t) h1 h2 qα hqα_mem
        rw [hpe.2, RatFuncDeg.le_iff_diffPoly_nonpos (hpos qβ hqβ_mem)
          (hpos qα hqα_mem) ha hb] at hle
        have hneg : (qβ.2.diffPoly qα.2).eval (hs t) = -P.eval (hs t) := by
          rw [RatFuncDeg.diffPoly_skew, Polynomial.eval_neg]
        rw [hneg] at hle
        exact lt_of_le_of_ne (by linarith) hne0.symm
    -- IVT produces `i + j + 1` strictly increasing roots of `P`
    have hex_root : ∀ t : Fin (i + j + 1), ∃ c : ℝ,
        hs ⟨t.val, by omega⟩ < c ∧ c < hs ⟨t.val + 1, by omega⟩ ∧ P.eval c = 0 := fun t => by
      have hlt : hs ⟨t.val, by omega⟩ < hs ⟨t.val + 1, by omega⟩ :=
        hs_mono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self t.val))
      by_cases hev : t.val % 2 = 0
      · have hneg := (hs_sign ⟨t.val, by omega⟩).1 hev
        have hpos' := (hs_sign ⟨t.val + 1, by omega⟩).2 (by dsimp; omega)
        obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc hlt.le P.continuous.continuousOn
          (show (0 : ℝ) ∈ Set.Icc (P.eval (hs ⟨t.val, by omega⟩))
            (P.eval (hs ⟨t.val + 1, by omega⟩)) from ⟨hneg.le, hpos'.le⟩)
        refine ⟨c, lt_of_le_of_ne hc.1 (fun h => by rw [← h] at hc0; exact hneg.ne hc0),
          lt_of_le_of_ne hc.2 (fun h => by rw [h] at hc0; exact hpos'.ne' hc0), hc0⟩
      · have hpos' := (hs_sign ⟨t.val, by omega⟩).2 hev
        have hneg := (hs_sign ⟨t.val + 1, by omega⟩).1 (by dsimp; omega)
        obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' hlt.le P.continuous.continuousOn
          (show (0 : ℝ) ∈ Set.Icc (P.eval (hs ⟨t.val + 1, by omega⟩))
            (P.eval (hs ⟨t.val, by omega⟩)) from ⟨hneg.le, hpos'.le⟩)
        refine ⟨c, lt_of_le_of_ne hc.1 (fun h => by rw [← h] at hc0; exact hpos'.ne' hc0),
          lt_of_le_of_ne hc.2 (fun h => by rw [h] at hc0; exact hneg.ne hc0), hc0⟩
    let cr : Fin (i + j + 1) → ℝ := fun t => (hex_root t).choose
    have hcr_mono : StrictMono cr := by
      intro t₁ t₂ ht
      have h1 := (hex_root t₁).choose_spec.2.1
      have h2 := (hex_root t₂).choose_spec.1
      have hle : hs ⟨t₁.val + 1, by omega⟩ ≤ hs ⟨t₂.val, by omega⟩ := by
        rcases (show t₁.val + 1 ≤ t₂.val by omega).eq_or_lt with heq | hlt'
        · exact le_of_eq (congrArg hs (Fin.ext heq))
        · exact (hs_mono (Fin.mk_lt_mk.mpr hlt')).le
      exact h1.trans (hle.trans_lt h2)
    have hcard_le : i + j + 1 ≤ P.roots.toFinset.card := by
      have hsub : (Finset.univ.image cr) ⊆ P.roots.toFinset := by
        intro c hc
        obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hc
        simp only [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
        exact (hex_root t).choose_spec.2.2
      have h1 : (Finset.univ.image cr).card = i + j + 1 := by
        rw [Finset.card_image_of_injective _ hcr_mono.injective, Finset.card_fin]
      exact h1 ▸ Finset.card_le_card hsub
    have hdeg : P.natDegree ≤ i + j := qα.2.diffPoly_natDegree_le qβ.2
    have hcard_roots := (Multiset.toFinset_card_le P.roots).trans (Polynomial.card_roots' P)
    omega

/-! ### Merging two reduced rational envelopes in $O((i + j)(|L| + |R|))$ ticks -/

/-- Append a winning piece `w` starting at `u` onto a reversed envelope accumulator `accRev`,
coalescing with the previous piece if indices agree. -/
def pushEnvPiece {i j : ℕ} (u : ℝ) (w : RatEnvPiece i j)
    (accRev : List (RatEnvPiece i j)) : List (RatEnvPiece i j) :=
  match accRev with
  | prev :: _ => if prev.idx = w.idx then accRev else ⟨u, w.idx, w.fn⟩ :: accRev
  | [] => [⟨u, w.idx, w.fn⟩]

/-- Pick the lexicographically smaller of two pieces `pL`, `pR` at sample point `m`. -/
noncomputable def pickMinPiece {i j : ℕ} (pL pR : RatEnvPiece i j) (m : ℝ) : RatEnvPiece i j :=
  if pL.fn.eval m < pR.fn.eval m ∨ (pL.fn.eval m = pR.fn.eval m ∧ pL.idx ≤ pR.idx) then pL else pR

/-- Walk over the sorted intersection roots `rs ⊆ (cur, hi)` between two pieces `pL`, `pR`,
appending winning pieces onto `accRev` in `rs.length + 1` ticks. -/
noncomputable def mergeTwoPiecesAuxM {i j : ℕ} (pL pR : RatEnvPiece i j) (hi : WithTop ℝ)
    (cur : ℝ) (rs : List ℝ) (accRev : List (RatEnvPiece i j)) :
    TimeM ℕ (List (RatEnvPiece i j)) :=
  match rs with
  | [] => do
    ✓
    let m := intervalMid cur hi
    pure (pushEnvPiece cur (pickMinPiece pL pR m) accRev)
  | r :: rest => do
    ✓
    let m := (cur + r) / 2
    let accRev' := pushEnvPiece cur (pickMinPiece pL pR m) accRev
    mergeTwoPiecesAuxM pL pR hi r rest accRev'

private lemma mergeTwoPiecesAuxM_time_len {i j : ℕ} (pL pR : RatEnvPiece i j) (hi : WithTop ℝ)
    (cur : ℝ) (rs : List ℝ) (accRev : List (RatEnvPiece i j)) :
    (mergeTwoPiecesAuxM pL pR hi cur rs accRev).time = rs.length + 1 ∧
    ⟪mergeTwoPiecesAuxM pL pR hi cur rs accRev⟫.length ≤ accRev.length + rs.length + 1 := by
  induction rs generalizing cur accRev with
  | nil =>
    simp only [mergeTwoPiecesAuxM, time_bind, time_tick, time_pure, ret_bind, ret_pure,
      List.length_nil]
    refine ⟨rfl, ?_⟩
    cases accRev with
    | nil => simp [pushEnvPiece]
    | cons _ _ => simp only [pushEnvPiece]; split_ifs <;> simp
  | cons r rest ih =>
    simp only [mergeTwoPiecesAuxM, time_bind, time_tick, ret_bind, List.length_cons]
    set accRev' := pushEnvPiece cur (pickMinPiece pL pR ((cur + r) / 2)) accRev
    have ⟨ht, hl⟩ := ih r accRev'
    have hlen' : accRev'.length ≤ accRev.length + 1 := by
      dsimp only [accRev']
      cases accRev with
      | nil => simp [pushEnvPiece]
      | cons _ _ => simp only [pushEnvPiece]; split_ifs <;> simp
    exact ⟨by omega, by omega⟩

/-- Two-pointer sweep merging two valid reduced lower envelopes starting at `u` on `(u, b)`. -/
noncomputable def mergeWalkM {i j : ℕ} (b : WithTop ℝ) (u : ℝ)
    (pL : RatEnvPiece i j) (tailL : List (RatEnvPiece i j))
    (pR : RatEnvPiece i j) (tailR : List (RatEnvPiece i j))
    (accRev : List (RatEnvPiece i j)) : TimeM ℕ (List (RatEnvPiece i j)) := do
  let nextL : WithTop ℝ := match tailL with | [] => b | q :: _ => (q.start : WithTop ℝ)
  let nextR : WithTop ℝ := match tailR with | [] => b | q :: _ => (q.start : WithTop ℝ)
  let v := min nextL nextR
  let rs ← polyRootsOnM (pL.fn.diffPoly pR.fn) u v
  let accRev' ← mergeTwoPiecesAuxM pL pR v u rs accRev
  match tailL, tailR with
  | [], [] => listReverseM accRev'
  | qL :: rL, [] => mergeWalkM b qL.start qL rL pR [] accRev'
  | [], qR :: rR => mergeWalkM b qR.start pL [] qR rR accRev'
  | qL :: rL, qR :: rR =>
    if qL.start < qR.start then mergeWalkM b qL.start qL rL pR (qR :: rR) accRev'
    else if qR.start < qL.start then mergeWalkM b qR.start pL (qL :: rL) qR rR accRev'
    else mergeWalkM b qL.start qL rL qR rR accRev'
termination_by tailL.length + tailR.length

private lemma mergeWalkM_time {i j : ℕ} (b : WithTop ℝ) (u : ℝ)
    (pL : RatEnvPiece i j) (tailL : List (RatEnvPiece i j))
    (pR : RatEnvPiece i j) (tailR : List (RatEnvPiece i j))
    (accRev : List (RatEnvPiece i j)) :
    (mergeWalkM b u pL tailL pR tailR accRev).time ≤
      accRev.length + (3 * (i + j) + 4) * (tailL.length + tailR.length + 1) := by
  induction hn : tailL.length + tailR.length using Nat.strong_induction_on
      generalizing u pL tailL pR tailR accRev with
  | ind d ih =>
    rw [mergeWalkM.eq_def]
    simp only [time_bind]
    have hlocal : ∀ v' : WithTop ℝ,
        (polyRootsOnM (pL.fn.diffPoly pR.fn) u v').time +
          (mergeTwoPiecesAuxM pL pR v' u ⟪polyRootsOnM (pL.fn.diffPoly pR.fn) u v'⟫ accRev).time ≤
            2 * (i + j) + 2 ∧
        ⟪mergeTwoPiecesAuxM pL pR v' u ⟪polyRootsOnM (pL.fn.diffPoly pR.fn) u v'⟫ accRev⟫.length ≤
          accRev.length + (i + j) + 1 := by
      intro v'
      have hrs_t : (polyRootsOnM (pL.fn.diffPoly pR.fn) u v').time ≤ i + j + 1 := by
        rw [polyRootsOnM_time]
        exact Nat.add_le_add_right (pL.fn.diffPoly_natDegree_le pR.fn) 1
      have hrs_l : ⟪polyRootsOnM (pL.fn.diffPoly pR.fn) u v'⟫.length ≤ i + j :=
        (polyRootsOnM_length_le _ _ _).trans (pL.fn.diffPoly_natDegree_le pR.fn)
      have ⟨hm_t, hm_l⟩ := mergeTwoPiecesAuxM_time_len pL pR v' u
        ⟪polyRootsOnM (pL.fn.diffPoly pR.fn) u v'⟫ accRev
      exact ⟨by omega, by omega⟩
    cases tailL with
    | nil =>
      cases tailR with
      | nil =>
        have ⟨h1, h2⟩ := hlocal (min b b)
        simp only [listReverseM_time]
        have hd0 : d = 0 := by simp at hn; omega
        rw [hd0]
        omega
      | cons qR rR =>
        dsimp only
        set v' := min b (qR.start : WithTop ℝ)
        set accRev' := ⟪mergeTwoPiecesAuxM pL pR v' u
          ⟪polyRootsOnM (pL.fn.diffPoly pR.fn) u v'⟫ accRev⟫
        have ⟨h1, h2⟩ := hlocal v'
        change accRev'.length ≤ accRev.length + (i + j) + 1 at h2
        have hrec := ih rR.length (by simp at hn; omega) qR.start pL [] qR rR accRev' (by simp)
        have hd : d = rR.length + 1 := by simp at hn; omega
        have hmul : (3 * (i + j) + 4) * (d + 1) =
            (3 * (i + j) + 4) * (rR.length + 1) + (3 * (i + j) + 4) := by rw [hd]; ring
        omega
    | cons qL rL =>
      cases tailR with
      | nil =>
        dsimp only
        set v' := min (qL.start : WithTop ℝ) b
        set accRev' := ⟪mergeTwoPiecesAuxM pL pR v' u
          ⟪polyRootsOnM (pL.fn.diffPoly pR.fn) u v'⟫ accRev⟫
        have ⟨h1, h2⟩ := hlocal v'
        change accRev'.length ≤ accRev.length + (i + j) + 1 at h2
        have hrec := ih rL.length (by simp at hn; omega) qL.start qL rL pR [] accRev' (by simp)
        have hd : d = rL.length + 1 := by simp at hn; omega
        have hmul : (3 * (i + j) + 4) * (d + 1) =
            (3 * (i + j) + 4) * (rL.length + 1) + (3 * (i + j) + 4) := by rw [hd]; ring
        omega
      | cons qR rR =>
        set v' := min (qL.start : WithTop ℝ) (qR.start : WithTop ℝ)
        set accRev' := ⟪mergeTwoPiecesAuxM pL pR v' u
          ⟪polyRootsOnM (pL.fn.diffPoly pR.fn) u v'⟫ accRev⟫
        have ⟨h1, h2⟩ := hlocal v'
        change accRev'.length ≤ accRev.length + (i + j) + 1 at h2
        have hd : d = rL.length + rR.length + 2 := by simp at hn; omega
        dsimp only
        split_ifs
        · have hrec := ih (rL.length + (qR :: rR).length) (by simp at hn ⊢; omega)
            qL.start qL rL pR (qR :: rR) accRev' rfl
          have hmul : (3 * (i + j) + 4) * (d + 1) =
              (3 * (i + j) + 4) * (rL.length + (qR :: rR).length + 1) + (3 * (i + j) + 4) := by
            simp only [List.length_cons, hd]; ring
          omega
        · have hrec := ih ((qL :: rL).length + rR.length) (by simp at hn ⊢; omega)
            qR.start pL (qL :: rL) qR rR accRev' rfl
          have hmul : (3 * (i + j) + 4) * (d + 1) =
              (3 * (i + j) + 4) * ((qL :: rL).length + rR.length + 1) + (3 * (i + j) + 4) := by
            simp only [List.length_cons, hd]; ring
          omega
        · have hrec := ih (rL.length + rR.length) (by simp at hn ⊢; omega)
            qL.start qL rL qR rR accRev' rfl
          have hle_m : (3 * (i + j) + 4) * (rL.length + rR.length + 1) + (3 * (i + j) + 4) ≤
              (3 * (i + j) + 4) * (d + 1) := by
            calc _ = (3 * (i + j) + 4) * (rL.length + rR.length + 2) := by ring
              _ ≤ (3 * (i + j) + 4) * (d + 1) := Nat.mul_le_mul_left _ (by omega)
          omega

/-- Helper: valid prefix invariant on `accRev.reverse` covering `(a, cur)` over `fam`. -/
private def ValidPrefix {i j : ℕ} (a : ℝ) (cur : WithTop ℝ) (fam : List (ℕ × RatFuncDeg i j))
    (accRev : List (RatEnvPiece i j)) : Prop :=
  (cur = (a : WithTop ℝ) ∧ accRev = []) ∨
  ((a : WithTop ℝ) < cur ∧ ValidRatLowerEnv a cur fam accRev.reverse)

/-- Pushing a winning piece `w` covering `(u, v)` onto a valid prefix covering `(a, u)` yields
a valid prefix covering `(a, v)`! -/
private lemma validPrefix_pushEnvPiece {i j : ℕ} {a u : ℝ} {v b : WithTop ℝ}
    {fam : List (ℕ × RatFuncDeg i j)} {accRev : List (RatEnvPiece i j)}
    (hpos : ∀ q ∈ fam, q.2.PosOn a b) (hnodup : (fam.map Prod.fst).Nodup)
    (ha_u : a ≤ u) (huv : (u : WithTop ℝ) < v) (hvb : v ≤ b)
    (hpref : ValidPrefix a (u : WithTop ℝ) fam accRev)
    {w : RatEnvPiece i j} (hw_mem : (w.idx, w.fn) ∈ fam)
    (hw_min : ∀ h : ℝ, u < h → (h : WithTop ℝ) < v → ∀ q ∈ fam, w.fn.eval h ≤ q.2.eval h)
    (hw_tie : ∀ q ∈ fam, w.fn.diffPoly q.2 = 0 → w.idx ≤ q.1) :
    ValidPrefix a v fam (pushEnvPiece u w accRev) := by
  have ha_v : (a : WithTop ℝ) < v := (WithTop.coe_le_coe.mpr ha_u).trans_lt huv
  right
  refine ⟨ha_v, ?_⟩
  rcases hpref with ⟨heq, rfl⟩ | ⟨ha_lt_u, hval⟩
  · have hau : u = a := WithTop.coe_inj.mp heq
    subst hau
    simp only [pushEnvPiece, List.reverse_cons, List.reverse_nil, List.nil_append]
    refine ⟨List.cons_ne_nil _ _, rfl, fun t ht => by simp at ht,
      fun p hp => by simp only [List.mem_singleton] at hp; rw [hp]; exact huv,
      fun t ht => by simp at ht,
      fun p hp => by simp only [List.mem_singleton] at hp; rw [hp]; exact hw_mem,
      fun t ht => ?_⟩
    have ht0 : t = 0 := by simp at ht; omega
    subst ht0
    refine ⟨fun h h1 h2 q hq => hw_min h h1 (by simpa [pieceEnd] using h2) q hq, hw_tie⟩
  · cases hacc : accRev with
    | nil =>
      rw [hacc] at hval; obtain ⟨hne, _⟩ := hval; exact (hne rfl).elim
    | cons prev rest =>
      rw [hacc] at hval
      obtain ⟨hne, hstart0, hinc, hlt_u, hred, hmem_f, hmin_p⟩ := hval
      set env := (prev :: rest).reverse
      have hlen_pos : 0 < env.length := by simp [env]
      have hlast : env[env.length - 1]'(by omega) = prev := by
        simp [env]
      unfold pushEnvPiece
      by_cases heq_idx : prev.idx = w.idx
      · -- Coalesce! `prev.fn = w.fn` by `hnodup`!
        simp only [heq_idx, ↓reduceIte]
        have hprev_eq_w : (prev.idx, prev.fn) = (w.idx, w.fn) := by
          obtain ⟨k1, hk1, he1⟩ := List.getElem_of_mem (hmem_f prev (by simp [env]))
          obtain ⟨k2, hk2, he2⟩ := List.getElem_of_mem hw_mem
          have h1 : (fam.map Prod.fst)[k1]'(by simp [hk1]) =
              (fam.map Prod.fst)[k2]'(by simp [hk2]) := by
            simp only [List.getElem_map]
            have := congrArg Prod.fst he1
            have := congrArg Prod.fst he2
            omega
          have hk12 : k1 = k2 := (List.Nodup.getElem_inj_iff hnodup).mp h1
          subst hk12
          exact he1.symm.trans he2
        have hfn_eq : prev.fn = w.fn := congrArg Prod.snd hprev_eq_w
        refine ⟨hne, hstart0, hinc, fun p hp => (hlt_u p hp).trans huv, hred, hmem_f,
          fun t ht => ?_⟩
        refine ⟨fun h h1 h2 q hq => ?_, (hmin_p t ht).2⟩
        by_cases hlast_t : t + 1 < env.length
        · have hpe : pieceEnd env v t = pieceEnd env (u : WithTop ℝ) t := by
            simp [pieceEnd, hlast_t]
          exact (hmin_p t ht).1 h h1 (hpe ▸ h2) q hq
        · change t < env.length at ht
          have ht_eq : t = env.length - 1 := by omega
          have hpe_v : pieceEnd env v t = v := by simp [pieceEnd, hlast_t]
          have hpe_u : pieceEnd env (u : WithTop ℝ) t = (u : WithTop ℝ) := by
            simp [pieceEnd, hlast_t]
          rw [hpe_v] at h2
          rcases lt_trichotomy h u with hlt | heq | hgt
          · exact (hmin_p t ht).1 h h1 (hpe_u.symm ▸ WithTop.coe_lt_coe.mpr hlt) q hq
          · -- At the single point `h = u`, use continuity from the right on `(u, v)`!
            rw [heq]
            have hfn_t : env[t].fn = w.fn := by
              have : env[t] = prev := by rw [← hlast]; congr 1
              rw [this, hfn_eq]
            rw [hfn_t]
            have ha_u_lt : a < u := WithTop.coe_lt_coe.mp ha_lt_u
            have hu_b : (u : WithTop ℝ) < b := huv.trans_le hvb
            have hc1 := RatFuncDeg.continuousAt_of_posOn (hpos _ hw_mem) ha_u_lt hu_b
            have hc2 := RatFuncDeg.continuousAt_of_posOn (hpos q hq) ha_u_lt hu_b
            let m := intervalMid u v
            have ⟨hm1, hm2⟩ := intervalMid_spec huv
            let s : ℕ → ℝ := fun n => u + (m - u) / ((n : ℝ) + 1)
            have hs_tend : Tendsto s atTop (𝓝 u) := by
              have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
                tendsto_one_div_add_atTop_nhds_zero_nat
              have h1' := h0.const_mul (m - u)
              have h2' := tendsto_const_nhds (x := u).add h1'
              simpa [s, div_eq_mul_inv] using h2'
            have hs_le : ∀ n : ℕ, w.fn.eval (s n) ≤ q.2.eval (s n) := fun n => by
              have hpos_d : (0 : ℝ) < (n : ℝ) + 1 := by positivity
              have hs1 : u < s n := by dsimp [s]; linarith [div_pos (sub_pos.mpr hm1) hpos_d]
              have hs2 : (s n : WithTop ℝ) < v := by
                have hle : (m - u) / ((n : ℝ) + 1) ≤ m - u :=
                  div_le_self (sub_pos.mpr hm1).le (by linarith [Nat.cast_nonneg (α := ℝ) n])
                exact (WithTop.coe_le_coe.mpr (by dsimp [s]; linarith)).trans_lt hm2
              exact hw_min (s n) hs1 hs2 q hq
            exact le_of_tendsto_of_tendsto (hc1.tendsto.comp hs_tend) (hc2.tendsto.comp hs_tend)
              (Eventually.of_forall hs_le)
          · have hfn_t : env[t].fn = w.fn := by
              have : env[t] = prev := by rw [← hlast]; congr 1
              rw [this, hfn_eq]
            rw [hfn_t]
            exact hw_min h hgt h2 q hq
      · -- Append new piece `⟨u, w.idx, w.fn⟩` at the right end of `env`!
        simp only [heq_idx, ↓reduceIte]
        rw [List.reverse_cons]
        set pNew : RatEnvPiece i j := ⟨u, w.idx, w.fn⟩
        set env' := env ++ [pNew]
        have hlen' : env'.length = env.length + 1 := by simp [env']
        refine ⟨List.append_ne_nil_of_right_ne_nil env (List.cons_ne_nil _ _),
          ?_, ?_, ?_, ?_, ?_, ?_⟩
        · change env'[0].start = a
          rw [List.getElem_append_left hlen_pos]; exact hstart0
        · intro t ht
          change env'[t].start < env'[t + 1].start
          by_cases hlt : t + 1 < env.length
          · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
            exact hinc t hlt
          · have ht_eq : t = env.length - 1 := by omega
            have h1 : env'[t]'(by omega) = prev := by
              rw [List.getElem_append_left (by omega)]
              have heq' : env[t]'(by omega) = env[env.length - 1]'(by omega) := by
                simp only [ht_eq]
              exact heq'.trans hlast
            have h2 : env'[t + 1]'ht = pNew := by
              rw [List.getElem_append_right (by omega)]
              simp [show t + 1 - env.length = 0 by omega]
            rw [h1, h2]
            exact WithTop.coe_lt_coe.mp (hlt_u prev (by simp [env]))
        · intro p hp
          rcases List.mem_append.mp hp with hp1 | hp2
          · exact (hlt_u p hp1).trans huv
          · simp only [List.mem_singleton] at hp2; rw [hp2]; exact huv
        · intro t ht
          change env'[t].idx ≠ env'[t + 1].idx
          by_cases hlt : t + 1 < env.length
          · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
            exact hred t hlt
          · have ht_eq : t = env.length - 1 := by omega
            have h1 : env'[t]'(by omega) = prev := by
              rw [List.getElem_append_left (by omega)]
              have heq' : env[t]'(by omega) = env[env.length - 1]'(by omega) := by
                simp only [ht_eq]
              exact heq'.trans hlast
            have h2 : env'[t + 1]'ht = pNew := by
              rw [List.getElem_append_right (by omega)]
              simp [show t + 1 - env.length = 0 by omega]
            rw [h1, h2]; exact heq_idx
        · intro p hp
          rcases List.mem_append.mp hp with hp1 | hp2
          · exact hmem_f p hp1
          · simp only [List.mem_singleton] at hp2; rw [hp2]; exact hw_mem
        · intro t ht
          by_cases hlt : t < env.length
          · have hget : env'[t]'ht = env[t]'hlt := List.getElem_append_left hlt
            have hpe : pieceEnd env' v t = pieceEnd env (u : WithTop ℝ) t := by
              unfold pieceEnd
              by_cases hlt1 : t + 1 < env.length
              · have hlt2 : t + 1 < env'.length := by omega
                simp only [hlt1, hlt2, ↓reduceDIte]
                rw [List.getElem_append_left hlt1]
              · have hlt2 : t + 1 < env'.length := by omega
                simp only [hlt1, hlt2, ↓reduceDIte]
                rw [List.getElem_append_right (by omega)]
                simp [show t + 1 - env.length = 0 by omega, pNew]
            change (∀ h : ℝ, (env'[t]'ht).start < h → (h : WithTop ℝ) < pieceEnd env' v t →
              ∀ q ∈ fam, (env'[t]'ht).fn.eval h ≤ q.2.eval h) ∧
              ∀ q ∈ fam, (env'[t]'ht).fn.diffPoly q.2 = 0 → (env'[t]'ht).idx ≤ q.1
            rw [hget, hpe]
            exact hmin_p t hlt
          · have ht_eq : t = env.length := by omega
            have hget : env'[t]'ht = pNew := by
              rw [List.getElem_append_right (by omega)]
              simp [show t - env.length = 0 by omega]
            have hpe : pieceEnd env' v t = v := by
              unfold pieceEnd; simp [show ¬ t + 1 < env'.length by omega]
            change (∀ h : ℝ, (env'[t]'ht).start < h → (h : WithTop ℝ) < pieceEnd env' v t →
              ∀ q ∈ fam, (env'[t]'ht).fn.eval h ≤ q.2.eval h) ∧
              ∀ q ∈ fam, (env'[t]'ht).fn.diffPoly q.2 = 0 → (env'[t]'ht).idx ≤ q.1
            rw [hget, hpe]
            exact ⟨hw_min, hw_tie⟩

/-- Correctness of `mergeTwoPiecesAuxM` on an elementary overlap `(cur, hi)`. -/
private lemma mergeTwoPiecesAuxM_spec {i j : ℕ} {a : ℝ} {b hi : WithTop ℝ}
    {famL famR : List (ℕ × RatFuncDeg i j)}
    (hpos : ∀ q ∈ famL ++ famR, q.2.PosOn a b)
    (hnodup : ((famL ++ famR).map Prod.fst).Nodup)
    (hhi_le : hi ≤ b) {pL pR : RatEnvPiece i j}
    (hpL_mem : (pL.idx, pL.fn) ∈ famL) (hpR_mem : (pR.idx, pR.fn) ∈ famR)
    (hpL_tie : ∀ q ∈ famL, pL.fn.diffPoly q.2 = 0 → pL.idx ≤ q.1)
    (hpR_tie : ∀ q ∈ famR, pR.fn.diffPoly q.2 = 0 → pR.idx ≤ q.1)
    (cur : ℝ) (ha_cur : a ≤ cur) (hcur_hi : (cur : WithTop ℝ) < hi)
    (hpL_min : ∀ h : ℝ, cur < h → (h : WithTop ℝ) < hi → ∀ q ∈ famL, pL.fn.eval h ≤ q.2.eval h)
    (hpR_min : ∀ h : ℝ, cur < h → (h : WithTop ℝ) < hi → ∀ q ∈ famR, pR.fn.eval h ≤ q.2.eval h)
    (rs : List ℝ) (hrs_pw : rs.Pairwise (· < ·))
    (hrs_in : ∀ r ∈ rs, cur < r ∧ (r : WithTop ℝ) < hi)
    (hrs_comp : ∀ r : ℝ, cur < r → (r : WithTop ℝ) < hi →
      (pL.fn.diffPoly pR.fn).eval r = 0 → pL.fn.diffPoly pR.fn = 0 ∨ r ∈ rs)
    (accRev : List (RatEnvPiece i j))
      (hpref : ValidPrefix a (cur : WithTop ℝ) (famL ++ famR) accRev) :
    ValidPrefix a hi (famL ++ famR) ⟪mergeTwoPiecesAuxM pL pR hi cur rs accRev⟫ := by
  have hpL_f : (pL.idx, pL.fn) ∈ famL ++ famR := List.mem_append_left _ hpL_mem
  have hpR_f : (pR.idx, pR.fn) ∈ famL ++ famR := List.mem_append_right _ hpR_mem
  have hstep : ∀ (u : ℝ) (v : WithTop ℝ) (m : ℝ), a ≤ u → (u : WithTop ℝ) < v → v ≤ hi →
      u < m → (m : WithTop ℝ) < v →
      (∀ r : ℝ, u < r → (r : WithTop ℝ) < v → (pL.fn.diffPoly pR.fn).eval r = 0 →
        pL.fn.diffPoly pR.fn = 0) →
      (∀ h : ℝ, u < h → (h : WithTop ℝ) < v → ∀ q ∈ famL, pL.fn.eval h ≤ q.2.eval h) →
      (∀ h : ℝ, u < h → (h : WithTop ℝ) < v → ∀ q ∈ famR, pR.fn.eval h ≤ q.2.eval h) →
      let w := pickMinPiece pL pR m
      (w.idx, w.fn) ∈ famL ++ famR ∧
      (∀ h : ℝ, u < h → (h : WithTop ℝ) < v → ∀ q ∈ famL ++ famR, w.fn.eval h ≤ q.2.eval h) ∧
      (∀ q ∈ famL ++ famR, w.fn.diffPoly q.2 = 0 → w.idx ≤ q.1) := by
    intro u v m hau huv hvhi hum hmv hno hLmin hRmin
    set P := pL.fn.diffPoly pR.fn
    have hPosL := hpos _ hpL_f
    have hPosR := hpos _ hpR_f
    have hmvb : (m : WithTop ℝ) < b := hmv.trans_le (hvhi.trans hhi_le)
    have ham : a < m := hau.trans_lt hum
    -- On root-free `(u, v)`, sign of `P.eval` is constant!
    have hconst_neg : P.eval m < 0 → ∀ h : ℝ, u < h → (h : WithTop ℝ) < v → P.eval h < 0 := by
      intro hpm h h1 h2
      by_contra hge
      have hph : 0 ≤ P.eval h := not_lt.mp hge
      have hP_ne : P ≠ 0 := fun h0 => by simp [h0] at hpm
      rcases le_or_gt m h with hmh | hhm
      · obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc hmh P.continuous.continuousOn
          (show (0 : ℝ) ∈ Set.Icc (P.eval m) (P.eval h) from ⟨hpm.le, hph⟩)
        exact hP_ne (hno c (hum.trans_le hc.1) ((WithTop.coe_le_coe.mpr hc.2).trans_lt h2) hc0)
      · obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' hhm.le P.continuous.continuousOn
          (show (0 : ℝ) ∈ Set.Icc (P.eval m) (P.eval h) from ⟨hpm.le, hph⟩)
        exact hP_ne (hno c (h1.trans_le hc.1) ((WithTop.coe_le_coe.mpr hc.2).trans_lt hmv) hc0)
    have hconst_pos : 0 < P.eval m → ∀ h : ℝ, u < h → (h : WithTop ℝ) < v → 0 < P.eval h := by
      intro hpm h h1 h2
      by_contra hle
      have hph : P.eval h ≤ 0 := not_lt.mp hle
      have hP_ne : P ≠ 0 := fun h0 => by simp [h0] at hpm
      rcases le_or_gt m h with hmh | hhm
      · obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' hmh P.continuous.continuousOn
          (show (0 : ℝ) ∈ Set.Icc (P.eval h) (P.eval m) from ⟨hph, hpm.le⟩)
        exact hP_ne (hno c (hum.trans_le hc.1) ((WithTop.coe_le_coe.mpr hc.2).trans_lt h2) hc0)
      · obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc hhm.le P.continuous.continuousOn
          (show (0 : ℝ) ∈ Set.Icc (P.eval h) (P.eval m) from ⟨hph, hpm.le⟩)
        exact hP_ne (hno c (h1.trans_le hc.1) ((WithTop.coe_le_coe.mpr hc.2).trans_lt hmv) hc0)
    dsimp only [pickMinPiece]
    by_cases hpick : pL.fn.eval m < pR.fn.eval m ∨ (pL.fn.eval m = pR.fn.eval m ∧ pL.idx ≤ pR.idx)
    · simp only [hpick, ↓reduceIte]
      have hP_le : ∀ h : ℝ, u < h → (h : WithTop ℝ) < v → pL.fn.eval h ≤ pR.fn.eval h := by
        intro h h1 h2
        rw [RatFuncDeg.le_iff_diffPoly_nonpos hPosL hPosR (hau.trans_lt h1)
          (h2.trans_le (hvhi.trans hhi_le))]
        rcases hpick with hlt | ⟨heq, _⟩
        · have hneg : P.eval m < 0 := by
            have := (RatFuncDeg.le_iff_diffPoly_nonpos hPosL hPosR ham hmvb).mp hlt.le
            have hne := mt (RatFuncDeg.eq_iff_diffPoly_eq_zero hPosL hPosR ham hmvb).mpr hlt.ne
            exact lt_of_le_of_ne this hne
          exact (hconst_neg hneg h h1 h2).le
        · have h0 := (RatFuncDeg.eq_iff_diffPoly_eq_zero hPosL hPosR ham hmvb).mp heq
          have hP0 := hno m hum hmv h0
          rw [show pL.fn.diffPoly pR.fn = 0 from hP0]; simp
      refine ⟨hpL_f, fun h h1 h2 q hq => ?_, fun q hq hdiff => ?_⟩
      · rcases List.mem_append.mp hq with hqL | hqR
        · exact hLmin h h1 h2 q hqL
        · exact (hP_le h h1 h2).trans (hRmin h h1 h2 q hqR)
      · rcases List.mem_append.mp hq with hqL | hqR
        · exact hpL_tie q hqL hdiff
        · -- `pL.fn = q.2` on `(a, b)`, so at `m`, `pR.fn.eval m ≤ q.2.eval m = pL.fn.eval m`!
          have hq_eq : pL.fn.eval m = q.2.eval m :=
            (RatFuncDeg.eq_iff_diffPoly_eq_zero hPosL (hpos q hq) ham hmvb).mpr (by simp [hdiff])
          have hRm : pR.fn.eval m ≤ pL.fn.eval m := hq_eq ▸ hRmin m hum hmv q hqR
          rcases hpick with hlt | ⟨heq, hidx_le⟩
          · exact (hlt.not_ge hRm).elim
          · have hP0 : P = 0 := hno m hum hmv
              ((RatFuncDeg.eq_iff_diffPoly_eq_zero hPosL hPosR ham hmvb).mp heq)
            have hR_diff : pR.fn.diffPoly q.2 = 0 := by
              -- `pL = pR` and `pL = q` on `(a, b)` -> `pR.diffPoly q = 0` on infinite `(a, b)`!
              by_contra hne0
              obtain ⟨x, hx1, hx2, hne⟩ :=
                exists_mem_Ioo_eval_ne_zero hne0 (huv.trans_le (hvhi.trans hhi_le))
              have hax : a < x := hau.trans_lt hx1
              have h1 : pL.fn.eval x = pR.fn.eval x :=
                (RatFuncDeg.eq_iff_diffPoly_eq_zero hPosL hPosR hax hx2).mpr (by
                  rw [show pL.fn.diffPoly pR.fn = 0 from hP0]; simp)
              have h2 : pL.fn.eval x = q.2.eval x :=
                (RatFuncDeg.eq_iff_diffPoly_eq_zero hPosL (hpos q hq) hax hx2).mpr (by simp [hdiff])
              exact hne ((RatFuncDeg.eq_iff_diffPoly_eq_zero hPosR (hpos q hq) hax hx2).mp
                (h1.symm.trans h2))
            exact hidx_le.trans (hpR_tie q hqR hR_diff)
    · simp only [hpick, ↓reduceIte]
      push Not at hpick
      have hP_ge : ∀ h : ℝ, u < h → (h : WithTop ℝ) < v → pR.fn.eval h ≤ pL.fn.eval h := by
        intro h h1 h2
        rcases hpick.1.eq_or_lt with heq | hlt
        · have h0 := (RatFuncDeg.eq_iff_diffPoly_eq_zero hPosL hPosR ham hmvb).mp heq.symm
          have hP0 := hno m hum hmv h0
          have h1' : pL.fn.eval h = pR.fn.eval h :=
            (RatFuncDeg.eq_iff_diffPoly_eq_zero hPosL hPosR (hau.trans_lt h1)
              (h2.trans_le (hvhi.trans hhi_le))).mpr (by
                rw [show pL.fn.diffPoly pR.fn = 0 from hP0]; simp)
          exact h1'.ge
        · have hposm : 0 < P.eval m := by
            have hle := (RatFuncDeg.le_iff_diffPoly_nonpos hPosR hPosL ham hmvb).mp hlt.le
            have hne := mt (RatFuncDeg.eq_iff_diffPoly_eq_zero hPosL hPosR ham hmvb).mpr hlt.ne'
            have hneg : (pR.fn.diffPoly pL.fn).eval m = -P.eval m := by
              rw [RatFuncDeg.diffPoly_skew, Polynomial.eval_neg]
            rw [hneg] at hle
            exact lt_of_le_of_ne (by linarith) (Ne.symm hne)
          have hposh := hconst_pos hposm h h1 h2
          rw [RatFuncDeg.le_iff_diffPoly_nonpos hPosR hPosL (hau.trans_lt h1)
            (h2.trans_le (hvhi.trans hhi_le))]
          have hneg : (pR.fn.diffPoly pL.fn).eval h = -P.eval h := by
            rw [RatFuncDeg.diffPoly_skew, Polynomial.eval_neg]
          linarith
      refine ⟨hpR_f, fun h h1 h2 q hq => ?_, fun q hq hdiff => ?_⟩
      · rcases List.mem_append.mp hq with hqL | hqR
        · exact (hP_ge h h1 h2).trans (hLmin h h1 h2 q hqL)
        · exact hRmin h h1 h2 q hqR
      · rcases List.mem_append.mp hq with hqL | hqR
        · have hq_eq : pR.fn.eval m = q.2.eval m :=
            (RatFuncDeg.eq_iff_diffPoly_eq_zero hPosR (hpos q hq) ham hmvb).mpr (by simp [hdiff])
          have hLm : pL.fn.eval m ≤ pR.fn.eval m := hq_eq ▸ hLmin m hum hmv q hqL
          have heq : pL.fn.eval m = pR.fn.eval m := le_antisymm hLm hpick.1
          have hidx_lt : pR.idx < pL.idx := hpick.2 heq
          have hP0 : P = 0 := hno m hum hmv
            ((RatFuncDeg.eq_iff_diffPoly_eq_zero hPosL hPosR ham hmvb).mp heq)
          have hL_diff : pL.fn.diffPoly q.2 = 0 := by
            by_contra hne0
            obtain ⟨x, hx1, hx2, hne⟩ :=
              exists_mem_Ioo_eval_ne_zero hne0 (huv.trans_le (hvhi.trans hhi_le))
            have hax : a < x := hau.trans_lt hx1
            have h1 : pL.fn.eval x = pR.fn.eval x :=
              (RatFuncDeg.eq_iff_diffPoly_eq_zero hPosL hPosR hax hx2).mpr (by
                rw [show pL.fn.diffPoly pR.fn = 0 from hP0]; simp)
            have h2 : pR.fn.eval x = q.2.eval x :=
              (RatFuncDeg.eq_iff_diffPoly_eq_zero hPosR (hpos q hq) hax hx2).mpr (by simp [hdiff])
            exact hne ((RatFuncDeg.eq_iff_diffPoly_eq_zero hPosL (hpos q hq) hax hx2).mp
              (h1.trans h2))
          exact hidx_lt.le.trans (hpL_tie q hqL hL_diff)
        · exact hpR_tie q hqR hdiff
  induction rs generalizing cur accRev with
  | nil =>
    simp only [mergeTwoPiecesAuxM, ret_bind, ret_pure]
    have ⟨hm1, hm2⟩ := intervalMid_spec hcur_hi
    have ⟨hw1, hw2, hw3⟩ := hstep cur hi (intervalMid cur hi) ha_cur hcur_hi le_rfl hm1 hm2
      (fun r h1 h2 hr => (hrs_comp r h1 h2 hr).resolve_right (List.not_mem_nil))
      hpL_min hpR_min
    exact validPrefix_pushEnvPiece hpos hnodup ha_cur hcur_hi hhi_le hpref hw1 hw2 hw3
  | cons r rest ih =>
    simp only [mergeTwoPiecesAuxM, ret_bind]
    have ⟨hcur_r, hr_hi⟩ := hrs_in r List.mem_cons_self
    have hm1 : cur < (cur + r) / 2 := by linarith
    have hm2 : (((cur + r) / 2 : ℝ) : WithTop ℝ) < (r : WithTop ℝ) :=
      WithTop.coe_lt_coe.mpr (by linarith)
    have hnoL : ∀ x : ℝ, cur < x → (x : WithTop ℝ) < (r : WithTop ℝ) →
        (pL.fn.diffPoly pR.fn).eval x = 0 → pL.fn.diffPoly pR.fn = 0 := by
      intro x hx1 hx2 hx0
      rcases hrs_comp x hx1 (hx2.trans hr_hi) hx0 with h0 | hmem
      · exact h0
      · rcases List.mem_cons.mp hmem with rfl | hmem'
        · exact (lt_irrefl _ hx2).elim
        · exact ((WithTop.coe_lt_coe.mp hx2).not_ge
            ((List.pairwise_cons.mp hrs_pw).1 x hmem').le).elim
    have ⟨hw1, hw2, hw3⟩ := hstep cur (r : WithTop ℝ) ((cur + r) / 2) ha_cur
      (WithTop.coe_lt_coe.mpr hcur_r) hr_hi.le hm1 hm2 hnoL
      (fun h h1 h2 => hpL_min h h1 (h2.trans hr_hi))
      (fun h h1 h2 => hpR_min h h1 (h2.trans hr_hi))
    have hpref' := validPrefix_pushEnvPiece hpos hnodup ha_cur (WithTop.coe_lt_coe.mpr hcur_r)
      (hr_hi.le.trans hhi_le) hpref hw1 hw2 hw3
    exact ih r (ha_cur.trans hcur_r.le) hr_hi
      (fun h h1 h2 => hpL_min h (hcur_r.trans h1) h2)
      (fun h h1 h2 => hpR_min h (hcur_r.trans h1) h2)
      (List.pairwise_cons.mp hrs_pw).2
      (fun x hx => ⟨(List.pairwise_cons.mp hrs_pw).1 x hx,
        (hrs_in x (List.mem_cons_of_mem r hx)).2⟩)
      (fun x h1 h2 hx0 => by
        rcases hrs_comp x (hcur_r.trans h1) h2 hx0 with h0 | hmem
        · exact Or.inl h0
        · rcases List.mem_cons.mp hmem with rfl | hmem'
          · exact (lt_irrefl _ h1).elim
          · exact Or.inr hmem')
      _ hpref'

/-- Helper: extract head-piece interval invariants from a suffix of a valid lower envelope. -/
private structure ValidSuffix {i j : ℕ} (a : ℝ) (b : WithTop ℝ) (fam : List (ℕ × RatFuncDeg i j))
    (u : ℝ) (p : RatEnvPiece i j) (tail : List (RatEnvPiece i j)) : Prop where
  ha_u : a ≤ u
  hu_next : (u : WithTop ℝ) < (match tail with | [] => b | q :: _ => (q.start : WithTop ℝ))
  hinc : ∀ t (ht : t + 1 < (p :: tail).length), (p :: tail)[t].start < (p :: tail)[t + 1].start
  hltb : ∀ q ∈ p :: tail, (q.start : WithTop ℝ) < b
  hmem : ∀ q ∈ p :: tail, (q.idx, q.fn) ∈ fam
  hmin : ∀ (t : ℕ) (ht : t < (p :: tail).length),
    (∀ h : ℝ, (p :: tail)[t].start < h → (h : WithTop ℝ) < pieceEnd (p :: tail) b t →
      ∀ q ∈ fam, (p :: tail)[t].fn.eval h ≤ q.2.eval h) ∧
    (∀ q ∈ fam, (p :: tail)[t].fn.diffPoly q.2 = 0 → (p :: tail)[t].idx ≤ q.1)
  hp_le : p.start ≤ u

private lemma validSuffix_of_validRatLowerEnv {i j : ℕ} {a : ℝ} {b : WithTop ℝ}
    {fam : List (ℕ × RatFuncDeg i j)} {p : RatEnvPiece i j} {tail : List (RatEnvPiece i j)}
    (hval : ValidRatLowerEnv a b fam (p :: tail)) :
    ValidSuffix a b fam a p tail := by
  obtain ⟨_, hstart0, hinc, hltb, _, hmem, hmin⟩ := hval
  have h0 : p.start = a := hstart0
  refine ⟨le_rfl, ?_, hinc, hltb, hmem, hmin, h0.le⟩
  cases tail with
  | nil => rw [← h0]; exact hltb p List.mem_cons_self
  | cons q r =>
    rw [← h0]; exact WithTop.coe_lt_coe.mpr (hinc 0 (by simp))

private lemma validSuffix_tail {i j : ℕ} {a u : ℝ} {b : WithTop ℝ}
    {fam : List (ℕ × RatFuncDeg i j)} {p q : RatEnvPiece i j} {r : List (RatEnvPiece i j)}
    (hsuf : ValidSuffix a b fam u p (q :: r)) :
    ValidSuffix a b fam q.start q r := by
  refine ⟨hsuf.ha_u.trans (WithTop.coe_lt_coe.mp hsuf.hu_next).le, ?_,
    fun t ht => hsuf.hinc (t + 1) (by simp at ht ⊢; omega),
    fun x hx => hsuf.hltb x (List.mem_cons_of_mem p hx),
    fun x hx => hsuf.hmem x (List.mem_cons_of_mem p hx),
    fun t ht => ?_, le_rfl⟩
  · cases r with
    | nil => exact hsuf.hltb q (List.mem_cons_of_mem p List.mem_cons_self)
    | cons q' r' => exact WithTop.coe_lt_coe.mpr (hsuf.hinc 1 (by simp))
  · have hpe : pieceEnd (q :: r) b t = pieceEnd (p :: q :: r) b (t + 1) := by
      unfold pieceEnd; simp
    rw [hpe]
    exact hsuf.hmin (t + 1) (by simp at ht ⊢; omega)

/-- Correctness of `mergeWalkM`: produces a valid reduced lower envelope of `famL ++ famR` on
`(a, b)`. -/
private lemma mergeWalkM_spec {i j : ℕ} {a : ℝ} {b : WithTop ℝ}
    {famL famR : List (ℕ × RatFuncDeg i j)}
    (hpos : ∀ q ∈ famL ++ famR, q.2.PosOn a b)
    (hnodup : ((famL ++ famR).map Prod.fst).Nodup)
    (u : ℝ) (pL : RatEnvPiece i j) (tailL : List (RatEnvPiece i j))
    (pR : RatEnvPiece i j) (tailR : List (RatEnvPiece i j))
    (hL : ValidSuffix a b famL u pL tailL) (hR : ValidSuffix a b famR u pR tailR)
    (accRev : List (RatEnvPiece i j)) (hpref : ValidPrefix a (u : WithTop ℝ) (famL ++ famR) accRev)
      :
    ValidRatLowerEnv a b (famL ++ famR) ⟪mergeWalkM b u pL tailL pR tailR accRev⟫ := by
  induction hn : tailL.length + tailR.length using Nat.strong_induction_on
      generalizing u pL tailL pR tailR accRev with
  | ind d ih =>
    rw [mergeWalkM.eq_def]
    simp only [ret_bind]
    have hpref_fn : ∀ (v : WithTop ℝ),
        (u : WithTop ℝ) < v → v ≤ b →
        v ≤ pieceEnd (pL :: tailL) b 0 →
        v ≤ pieceEnd (pR :: tailR) b 0 →
        ValidPrefix a v (famL ++ famR)
          ⟪mergeTwoPiecesAuxM pL pR v u ⟪polyRootsOnM (pL.fn.diffPoly pR.fn) u v⟫ accRev⟫ := by
      intro v huv hvb hvL hvR
      have hpL_min : ∀ h : ℝ, u < h → (h : WithTop ℝ) < v →
          ∀ q ∈ famL, pL.fn.eval h ≤ q.2.eval h := fun h h1 h2 =>
        (hL.hmin 0 (by simp)).1 h (hL.hp_le.trans_lt h1) (h2.trans_le hvL)
      have hpR_min : ∀ h : ℝ, u < h → (h : WithTop ℝ) < v →
          ∀ q ∈ famR, pR.fn.eval h ≤ q.2.eval h := fun h h1 h2 =>
        (hR.hmin 0 (by simp)).1 h (hR.hp_le.trans_lt h1) (h2.trans_le hvR)
      exact mergeTwoPiecesAuxM_spec hpos hnodup hvb
        (hL.hmem pL List.mem_cons_self) (hR.hmem pR List.mem_cons_self)
        (hL.hmin 0 (by simp)).2 (hR.hmin 0 (by simp)).2
        u hL.ha_u huv hpL_min hpR_min
        ⟪polyRootsOnM (pL.fn.diffPoly pR.fn) u v⟫
        (polyRootsOnM_sorted _ _ _)
        (fun r hr => ⟨(polyRootsOnM_sound _ _ _ hr).2.1, (polyRootsOnM_sound _ _ _ hr).2.2⟩)
        (fun r h1 h2 hr => by
          by_cases h0 : pL.fn.diffPoly pR.fn = 0
          · exact Or.inl h0
          · exact Or.inr ((polyRootsOnM_mem h0 u v r).mpr ⟨hr, h1, h2⟩))
        accRev hpref
    cases tailL with
    | nil =>
      cases tailR with
      | nil =>
        have hpref' := hpref_fn (min b b) (lt_min hL.hu_next hR.hu_next)
          (min_le_left _ _) (by simp [pieceEnd]) (by simp [pieceEnd])
        simp only [min_self] at hpref' ⊢
        simp only [listReverseM_ret]
        rcases hpref' with ⟨hba, _⟩ | ⟨_, hval⟩
        · have hab : (a : WithTop ℝ) < b := (WithTop.coe_le_coe.mpr hL.ha_u).trans_lt hL.hu_next
          exact (hab.ne' hba).elim
        · exact hval
      | cons qR rR =>
        have hv_eq : min b (qR.start : WithTop ℝ) = (qR.start : WithTop ℝ) :=
          min_eq_right (hR.hltb qR (List.mem_cons_of_mem _ List.mem_cons_self)).le
        have hpref0 := hpref_fn (min b (qR.start : WithTop ℝ)) (lt_min hL.hu_next hR.hu_next)
          (min_le_left _ _) (by simp [pieceEnd]) (by simp [pieceEnd])
        have hpref' : ValidPrefix a (qR.start : WithTop ℝ) (famL ++ famR) _ :=
          Eq.mp (congrArg (fun x => ValidPrefix a x (famL ++ famR) _) hv_eq) hpref0
        have hL' : ValidSuffix a b famL qR.start pL [] :=
          ⟨hL.ha_u.trans (WithTop.coe_lt_coe.mp hR.hu_next).le,
            hR.hltb qR (List.mem_cons_of_mem _ List.mem_cons_self),
            hL.hinc, hL.hltb, hL.hmem, hL.hmin,
            hL.hp_le.trans (WithTop.coe_lt_coe.mp hR.hu_next).le⟩
        exact ih rR.length (by simp at hn; omega) qR.start pL [] qR rR hL'
          (validSuffix_tail hR) _ hpref' (by simp)
    | cons qL rL =>
      cases tailR with
      | nil =>
        have hv_eq : min (qL.start : WithTop ℝ) b = (qL.start : WithTop ℝ) :=
          min_eq_left (hL.hltb qL (List.mem_cons_of_mem _ List.mem_cons_self)).le
        have hpref0 := hpref_fn (min (qL.start : WithTop ℝ) b) (lt_min hL.hu_next hR.hu_next)
          (min_le_right _ _) (by simp [pieceEnd]) (by simp [pieceEnd])
        have hpref' : ValidPrefix a (qL.start : WithTop ℝ) (famL ++ famR) _ :=
          Eq.mp (congrArg (fun x => ValidPrefix a x (famL ++ famR) _) hv_eq) hpref0
        have hR' : ValidSuffix a b famR qL.start pR [] :=
          ⟨hR.ha_u.trans (WithTop.coe_lt_coe.mp hL.hu_next).le,
            hL.hltb qL (List.mem_cons_of_mem _ List.mem_cons_self),
            hR.hinc, hR.hltb, hR.hmem, hR.hmin,
            hR.hp_le.trans (WithTop.coe_lt_coe.mp hL.hu_next).le⟩
        exact ih rL.length (by simp at hn; omega) qL.start qL rL pR []
          (validSuffix_tail hL) hR' _ hpref' (by simp)
      | cons qR rR =>
        have hpref0 := hpref_fn (min (qL.start : WithTop ℝ) (qR.start : WithTop ℝ))
          (lt_min hL.hu_next hR.hu_next)
          ((min_le_left _ _).trans (hL.hltb qL (List.mem_cons_of_mem _ List.mem_cons_self)).le)
          (by simp [pieceEnd]) (by simp [pieceEnd])
        dsimp only
        by_cases hltLR : qL.start < qR.start
        · simp only [hltLR, ↓reduceIte]
          have hv_eq : min (qL.start : WithTop ℝ) (qR.start : WithTop ℝ) = (qL.start : WithTop ℝ) :=
            min_eq_left (WithTop.coe_le_coe.mpr hltLR.le)
          have hpref' : ValidPrefix a (qL.start : WithTop ℝ) (famL ++ famR) _ :=
            Eq.mp (congrArg (fun x => ValidPrefix a x (famL ++ famR) _) hv_eq) hpref0
          have hR' : ValidSuffix a b famR qL.start pR (qR :: rR) :=
            ⟨hR.ha_u.trans (WithTop.coe_lt_coe.mp hL.hu_next).le, WithTop.coe_lt_coe.mpr hltLR,
              hR.hinc, hR.hltb, hR.hmem, hR.hmin,
              hR.hp_le.trans (WithTop.coe_lt_coe.mp hL.hu_next).le⟩
          exact ih (rL.length + (qR :: rR).length) (by simp at hn ⊢; omega)
            qL.start qL rL pR (qR :: rR) (validSuffix_tail hL) hR' _ hpref' rfl
        · simp only [hltLR, ↓reduceIte]
          by_cases hltRL : qR.start < qL.start
          · simp only [hltRL, ↓reduceIte]
            have hv_eq : min (qL.start : WithTop ℝ) (qR.start : WithTop ℝ) =
                (qR.start : WithTop ℝ) := min_eq_right (WithTop.coe_le_coe.mpr hltRL.le)
            have hpref' : ValidPrefix a (qR.start : WithTop ℝ) (famL ++ famR) _ :=
              Eq.mp (congrArg (fun x => ValidPrefix a x (famL ++ famR) _) hv_eq) hpref0
            have hL' : ValidSuffix a b famL qR.start pL (qL :: rL) :=
              ⟨hL.ha_u.trans (WithTop.coe_lt_coe.mp hR.hu_next).le, WithTop.coe_lt_coe.mpr hltRL,
                hL.hinc, hL.hltb, hL.hmem, hL.hmin,
                hL.hp_le.trans (WithTop.coe_lt_coe.mp hR.hu_next).le⟩
            exact ih ((qL :: rL).length + rR.length) (by simp at hn ⊢; omega)
              qR.start pL (qL :: rL) qR rR hL' (validSuffix_tail hR) _ hpref' rfl
          · simp only [hltRL, ↓reduceIte]
            have heq : qL.start = qR.start := le_antisymm (not_lt.mp hltRL) (not_lt.mp hltLR)
            have hv_eq : min (qL.start : WithTop ℝ) (qR.start : WithTop ℝ) =
                (qL.start : WithTop ℝ) := min_eq_left (WithTop.coe_le_coe.mpr heq.le)
            have hpref' : ValidPrefix a (qL.start : WithTop ℝ) (famL ++ famR) _ :=
              Eq.mp (congrArg (fun x => ValidPrefix a x (famL ++ famR) _) hv_eq) hpref0
            have hR' : ValidSuffix a b famR qL.start qR rR := heq.symm ▸ validSuffix_tail hR
            exact ih (rL.length + rR.length) (by simp at hn ⊢; omega)
              qL.start qL rL qR rR (validSuffix_tail hL) hR' _ hpref' rfl

/-- Linear-time list splitting into prefix of length `k` and suffix in `TimeM ℕ`. -/
def ratSplitAtM {α : Type*} : ℕ → List α → TimeM ℕ (List α × List α)
  | 0, xs => pure ([], xs)
  | _, [] => pure ([], [])
  | k + 1, x :: xs => do
    ✓
    let (l, r) ← ratSplitAtM k xs
    pure (x :: l, r)

private lemma ratSplitAtM_spec {α : Type*} (k : ℕ) (xs : List α) :
    ⟪ratSplitAtM k xs⟫.1 ++ ⟪ratSplitAtM k xs⟫.2 = xs ∧
    ⟪ratSplitAtM k xs⟫.1.length = min k xs.length ∧
    (ratSplitAtM k xs).time ≤ k := by
  induction k generalizing xs with
  | zero => simp [ratSplitAtM]
  | succ k ih =>
    cases xs with
    | nil => simp [ratSplitAtM]
    | cons x xs =>
      simp only [ratSplitAtM, ret_bind, ret_pure, time_bind, time_tick, time_pure,
        List.cons_append, List.length_cons]
      obtain ⟨h1, h2, h3⟩ := ih xs
      exact ⟨congrArg (x :: ·) h1, by omega, by omega⟩

/-- Divide-and-conquer lower envelope of a nonempty indexed family `fam` of functions in
$\Pi_{i, j}$ on `(a, b)`, running in $O((i + j) \lambda_{i+j}(|fam|) \log |fam|)$ time. -/
noncomputable def computeRatLowerEnvM {i j : ℕ} (a : ℝ) (b : WithTop ℝ)
    (fam : List (ℕ × RatFuncDeg i j)) : TimeM ℕ (List (RatEnvPiece i j)) :=
  match fam with
  | [] => pure []
  | [x] => do
    ✓
    pure [⟨a, x.1, x.2⟩]
  | x :: y :: rest => do
    let m := (x :: y :: rest).length
    let _ ← ratSplitAtM (m / 2) (x :: y :: rest)
    let famL := (x :: y :: rest).take (m / 2)
    let famR := (x :: y :: rest).drop (m / 2)
    let envL ← computeRatLowerEnvM a b famL
    let envR ← computeRatLowerEnvM a b famR
    match envL, envR with
    | pL :: tL, pR :: tR => mergeWalkM b a pL tL pR tR []
    | _, _ => pure []
termination_by fam.length
decreasing_by
  · simp only [List.length_take, List.length_cons]; omega
  · simp only [List.length_drop, List.length_cons]; omega

/-- Exactness of `computeRatLowerEnvM`: returns a valid reduced lower envelope of `fam` on
`(a, b)`. -/
theorem computeRatLowerEnvM_spec {i j : ℕ} {a : ℝ} {b : WithTop ℝ} (hab : (a : WithTop ℝ) < b)
    (fam : List (ℕ × RatFuncDeg i j)) (hne : fam ≠ [])
    (hpos : ∀ q ∈ fam, q.2.PosOn a b) (hnodup : (fam.map Prod.fst).Nodup) :
    ValidRatLowerEnv a b fam ⟪computeRatLowerEnvM a b fam⟫ := by
  induction hn : fam.length using Nat.strong_induction_on generalizing fam with
  | ind m ih =>
    cases fam with
    | nil => exact (hne rfl).elim
    | cons x tail =>
      cases tail with
      | nil =>
        rw [computeRatLowerEnvM]
        simp only [ret_bind, ret_pure]
        refine ⟨List.cons_ne_nil _ _, rfl, fun t ht => by simp at ht,
          fun p hp => by simp only [List.mem_singleton] at hp; rw [hp]; exact hab,
          fun t ht => by simp at ht,
          fun p hp => by simp only [List.mem_singleton] at hp; rw [hp]; exact List.mem_cons_self,
          fun t ht => ?_⟩
        have ht0 : t = 0 := by simp at ht; omega
        subst ht0
        refine ⟨fun h _ _ q hq => by simp only [List.mem_singleton] at hq; rw [hq]; exact le_rfl,
          fun q hq _ => by simp only [List.mem_singleton] at hq; rw [hq]; exact le_rfl⟩
      | cons y rest =>
        rw [computeRatLowerEnvM]
        simp only [ret_bind]
        set xs := x :: y :: rest
        set famL := xs.take (xs.length / 2)
        set famR := xs.drop (xs.length / 2)
        have hcat : famL ++ famR = xs := List.take_append_drop _ _
        have hlen : famL.length = min (xs.length / 2) xs.length := List.length_take
        have hlen_sum : famL.length + famR.length = xs.length := by
          rw [← List.length_append, hcat]
        have hL_pos : 0 < famL.length := by simp [xs] at hlen; omega
        have hR_pos : 0 < famR.length := by simp [xs] at hlen hlen_sum; omega
        have hL_lt : famL.length < m := by omega
        have hR_lt : famR.length < m := by omega
        have hnodup' : ((famL ++ famR).map Prod.fst).Nodup := hcat ▸ hnodup
        have hndL : (famL.map Prod.fst).Nodup :=
          (List.nodup_append.mp (by simpa [List.map_append] using hnodup')).1
        have hndR : (famR.map Prod.fst).Nodup :=
          (List.nodup_append.mp (by simpa [List.map_append] using hnodup')).2.1
        have hvalL := ih famL.length hL_lt famL (List.ne_nil_of_length_pos hL_pos)
          (fun q hq => hpos q (hcat ▸ List.mem_append_left _ hq)) hndL rfl
        have hvalR := ih famR.length hR_lt famR (List.ne_nil_of_length_pos hR_pos)
          (fun q hq => hpos q (hcat ▸ List.mem_append_right _ hq)) hndR rfl
        cases hEL : ⟪computeRatLowerEnvM a b famL⟫ with
        | nil => rw [hEL] at hvalL; exact (hvalL.1 rfl).elim
        | cons pL tL =>
          cases hER : ⟪computeRatLowerEnvM a b famR⟫ with
          | nil => rw [hER] at hvalR; exact (hvalR.1 rfl).elim
          | cons pR tR =>
            rw [hEL] at hvalL
            rw [hER] at hvalR
            rw [← hcat]
            exact mergeWalkM_spec (hcat ▸ hpos) hnodup' a pL tL pR tR
              (validSuffix_of_validRatLowerEnv hvalL) (validSuffix_of_validRatLowerEnv hvalR)
              [] (Or.inl ⟨rfl, rfl⟩)

/-- Helper: `Nat.clog 2 (m / 2) + 1 ≤ Nat.clog 2 m` and `Nat.clog 2 (m - m / 2) + 1 ≤ Nat.clog 2 m`
for every `m ≥ 2`. -/
private lemma clog_halves_le {m : ℕ} (hm : 2 ≤ m) :
    Nat.clog 2 (m / 2) + 1 ≤ Nat.clog 2 m ∧ Nat.clog 2 (m - m / 2) + 1 ≤ Nat.clog 2 m := by
  have h1 : m - m / 2 = (m + 1) / 2 := by omega
  have h2 : Nat.clog 2 ((m + 1) / 2) + 1 = Nat.clog 2 m := by
    rw [Nat.clog_of_one_lt one_lt_two (by omega : 1 < m)]
    have : (m + 2 - 1) / 2 = (m + 1) / 2 := by omega
    rw [this]
  have h3 : Nat.clog 2 (m / 2) ≤ Nat.clog 2 ((m + 1) / 2) := Nat.clog_mono_right 2 (by omega)
  exact ⟨by omega, by rw [h1, h2]⟩

/-- Running time of `computeRatLowerEnvM`:
$O((i + j) \lambda_{i+j}(m) \log m)$ ticks (specifically at most
`(4 * (i + j) + 6) * davenportSchinzel (i + j) fam.length * (Nat.clog 2 fam.length + 1)` when
`1 ≤ i + j`). -/
theorem computeRatLowerEnvM_time {i j : ℕ} (hij : 1 ≤ i + j) {a : ℝ} {b : WithTop ℝ}
    (hab : (a : WithTop ℝ) < b) (fam : List (ℕ × RatFuncDeg i j))
    (hpos : ∀ q ∈ fam, q.2.PosOn a b) (hnodup : (fam.map Prod.fst).Nodup) :
    (computeRatLowerEnvM a b fam).time ≤
      (4 * (i + j) + 6) * davenportSchinzel (i + j) fam.length * (Nat.clog 2 fam.length + 1) := by
  induction hn : fam.length using Nat.strong_induction_on generalizing fam with
  | ind m ih =>
    cases fam with
    | nil => rw [computeRatLowerEnvM]; simp
    | cons x tail =>
      cases tail with
      | nil =>
        subst hn
        rw [computeRatLowerEnvM]
        simp only [time_bind, time_tick, time_pure, List.length_singleton]
        have hlam : 1 ≤ davenportSchinzel (i + j) 1 := le_davenportSchinzel hij 1
        have h1 : 1 ≤ 4 * (i + j) + 6 := by omega
        have h2 : 1 ≤ Nat.clog 2 1 + 1 := by omega
        calc 1 + 0 = 1 * 1 * 1 := by omega
          _ ≤ (4 * (i + j) + 6) * davenportSchinzel (i + j) 1 * (Nat.clog 2 1 + 1) :=
              Nat.mul_le_mul (Nat.mul_le_mul h1 hlam) h2
      | cons y rest =>
        subst hn
        rw [computeRatLowerEnvM]
        simp only [time_bind]
        set xs := x :: y :: rest
        have hxs_ge2 : 2 ≤ xs.length := by simp [xs]
        have ⟨_, _, hsplit_t⟩ := ratSplitAtM_spec (xs.length / 2) xs
        set famL := xs.take (xs.length / 2)
        set famR := xs.drop (xs.length / 2)
        have hcat : famL ++ famR = xs := List.take_append_drop _ _
        have hlen : famL.length = min (xs.length / 2) xs.length := List.length_take
        have hlen_sum : famL.length + famR.length = xs.length := by
          rw [← List.length_append, hcat]
        have hL_pos : 0 < famL.length := by simp [xs] at hlen; omega
        have hR_pos : 0 < famR.length := by simp [xs] at hlen hlen_sum; omega
        have hnodup' : ((famL ++ famR).map Prod.fst).Nodup := hcat ▸ hnodup
        have hndL : (famL.map Prod.fst).Nodup :=
          (List.nodup_append.mp (by simpa [List.map_append] using hnodup')).1
        have hndR : (famR.map Prod.fst).Nodup :=
          (List.nodup_append.mp (by simpa [List.map_append] using hnodup')).2.1
        have hposL : ∀ q ∈ famL, q.2.PosOn a b :=
          fun q hq => hpos q (hcat ▸ List.mem_append_left _ hq)
        have hposR : ∀ q ∈ famR, q.2.PosOn a b :=
          fun q hq => hpos q (hcat ▸ List.mem_append_right _ hq)
        have hvalL :=
          computeRatLowerEnvM_spec hab famL (List.ne_nil_of_length_pos hL_pos) hposL hndL
        have hvalR :=
          computeRatLowerEnvM_spec hab famR (List.ne_nil_of_length_pos hR_pos) hposR hndR
        have hlenEL : ⟪computeRatLowerEnvM a b famL⟫.length ≤
            davenportSchinzel (i + j) famL.length :=
          validRatLowerEnv_length_le_lambda hposL hndL hvalL
        have hlenER : ⟪computeRatLowerEnvM a b famR⟫.length ≤
            davenportSchinzel (i + j) famR.length :=
          validRatLowerEnv_length_le_lambda hposR hndR hvalR
        have htL := ih famL.length (by omega) famL hposL hndL rfl
        have htR := ih famR.length (by omega) famR hposR hndR rfl
        have ⟨hcL, hcR⟩ := clog_halves_le hxs_ge2
        have hfamL_eq : famL.length = xs.length / 2 := by omega
        have hfamR_eq : famR.length = xs.length - xs.length / 2 := by omega
        have hcL' : Nat.clog 2 famL.length + 1 ≤ Nat.clog 2 xs.length := by rw [hfamL_eq]; exact hcL
        have hcR' : Nat.clog 2 famR.length + 1 ≤ Nat.clog 2 xs.length := by rw [hfamR_eq]; exact hcR
        have hsup : davenportSchinzel (i + j) famL.length + davenportSchinzel (i + j) famR.length ≤
            davenportSchinzel (i + j) xs.length := by
          rw [← hlen_sum]; exact davenportSchinzel_superadd hij famL.length famR.length
        have hxs_le_lam : xs.length ≤ davenportSchinzel (i + j) xs.length :=
          le_davenportSchinzel hij xs.length
        set C := 4 * (i + j) + 6
        have htLR : (computeRatLowerEnvM a b famL).time + (computeRatLowerEnvM a b famR).time ≤
            C * davenportSchinzel (i + j) xs.length * Nat.clog 2 xs.length := by
          calc (computeRatLowerEnvM a b famL).time + (computeRatLowerEnvM a b famR).time
              ≤ C * davenportSchinzel (i + j) famL.length * (Nat.clog 2 famL.length + 1) +
                C * davenportSchinzel (i + j) famR.length * (Nat.clog 2 famR.length + 1) :=
                Nat.add_le_add htL htR
            _ ≤ C * davenportSchinzel (i + j) famL.length * Nat.clog 2 xs.length +
                C * davenportSchinzel (i + j) famR.length * Nat.clog 2 xs.length :=
                Nat.add_le_add (Nat.mul_le_mul_left _ hcL') (Nat.mul_le_mul_left _ hcR')
            _ = C * (davenportSchinzel (i + j) famL.length +
                davenportSchinzel (i + j) famR.length) * Nat.clog 2 xs.length := by ring
            _ ≤ C * davenportSchinzel (i + j) xs.length * Nat.clog 2 xs.length :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hsup)
        have hmerge_t : (match ⟪computeRatLowerEnvM a b famL⟫, ⟪computeRatLowerEnvM a b famR⟫ with
            | pL :: tL, pR :: tR => mergeWalkM b a pL tL pR tR []
            | _, _ => pure []).time ≤
            (3 * (i + j) + 4) * davenportSchinzel (i + j) xs.length := by
          cases hEL : ⟪computeRatLowerEnvM a b famL⟫ with
          | nil => simp
          | cons pL tL =>
            cases hER : ⟪computeRatLowerEnvM a b famR⟫ with
            | nil => simp
            | cons pR tR =>
              have hm := mergeWalkM_time b a pL tL pR tR []
              simp only [List.length_nil, zero_add] at hm
              rw [hEL] at hlenEL; rw [hER] at hlenER
              simp only [List.length_cons] at hlenEL hlenER
              have hlen_le : tL.length + tR.length + 1 ≤ davenportSchinzel (i + j) xs.length := by
                omega
              exact hm.trans (Nat.mul_le_mul_left _ hlen_le)
        have hstep_le : (ratSplitAtM (xs.length / 2) xs).time +
            (3 * (i + j) + 4) * davenportSchinzel (i + j) xs.length ≤
            C * davenportSchinzel (i + j) xs.length := by
          have h1 : (ratSplitAtM (xs.length / 2) xs).time ≤ davenportSchinzel (i + j) xs.length :=
            hsplit_t.trans ((Nat.div_le_self _ _).trans hxs_le_lam)
          calc (ratSplitAtM (xs.length / 2) xs).time +
                (3 * (i + j) + 4) * davenportSchinzel (i + j) xs.length
              ≤ 1 * davenportSchinzel (i + j) xs.length +
                (3 * (i + j) + 4) * davenportSchinzel (i + j) xs.length := by omega
            _ = (3 * (i + j) + 5) * davenportSchinzel (i + j) xs.length := by ring
            _ ≤ C * davenportSchinzel (i + j) xs.length :=
                Nat.mul_le_mul_right _ (by dsimp [C]; omega)
        have htotal : C * davenportSchinzel (i + j) xs.length * Nat.clog 2 xs.length +
            C * davenportSchinzel (i + j) xs.length =
            (4 * (i + j) + 6) * davenportSchinzel (i + j) xs.length * (Nat.clog 2 xs.length +
              1) := by
          dsimp only [C]; ring
        dsimp only [C] at htLR hstep_le htotal ⊢
        omega

/-- Helper: given a valid lower envelope `env` on `(a, b)` and a subinterval `(lo, hi) ⊆ (a, b)`
containing NO breakpoint of `env`, the unique active piece covering `(lo, hi)` represents the exact
pointwise minimum over `fam` on `(lo, hi)`. -/
theorem validRatLowerEnv_active_on_subinterval {i j : ℕ} {a lo : ℝ} {b hi : WithTop ℝ}
    {fam : List (ℕ × RatFuncDeg i j)} {env : List (RatEnvPiece i j)}
    (hval : ValidRatLowerEnv a b fam env)
    (halo : a ≤ lo) (_hlohi : (lo : WithTop ℝ) < hi) (hhib : hi ≤ b)
    (hnobp : ∀ p ∈ env, p.start ≤ lo ∨ hi ≤ (p.start : WithTop ℝ)) :
    ∃ p ∈ env, ∀ h : ℝ, lo < h → (h : WithTop ℝ) < hi →
      ∀ q ∈ fam, p.fn.eval h ≤ q.2.eval h := by
  obtain ⟨hne, hstart0, hinc, _, _, _, hmin⟩ := hval
  -- Pick the largest index `t < env.length` with `env[t].start ≤ lo`
  let S : Finset (Fin env.length) := Finset.univ.filter (fun t => env[t.val].start ≤ lo)
  have hS_ne : S.Nonempty := ⟨⟨0, List.length_pos_of_ne_nil hne⟩, by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; rw [hstart0]; exact halo⟩
  set t0 := S.max' hS_ne
  have ht0_mem : env[t0.val].start ≤ lo := by
    have := Finset.max'_mem S hS_ne
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact this
  have ht0_end : hi ≤ pieceEnd env b t0.val := by
    unfold pieceEnd
    split_ifs with hnext
    · rcases hnobp env[t0.val + 1] (List.getElem_mem hnext) with hle | hge
      · exfalso
        have hmem_next : (⟨t0.val + 1, hnext⟩ : Fin env.length) ∈ S := by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; exact hle
        have := Finset.le_max' S ⟨t0.val + 1, hnext⟩ hmem_next
        change t0.val + 1 ≤ t0.val at this; omega
      · exact hge
    · exact hhib
  refine ⟨env[t0.val], List.getElem_mem t0.isLt, fun h h1 h2 =>
    (hmin t0.val t0.isLt).1 h (ht0_mem.trans_lt h1) (h2.trans_le ht0_end)⟩

/-- Linear-time scan finding the last piece in `env` with `p.start ≤ lo` (matching
`validRatLowerEnv_active_on_subinterval`). -/
noncomputable def activeRatPieceAuxM {i j : ℕ} (cur : RatEnvPiece i j) (lo : ℝ) :
    List (RatEnvPiece i j) → TimeM ℕ (RatEnvPiece i j)
  | [] => pure cur
  | p :: rest => do
    ✓
    if p.start ≤ lo then activeRatPieceAuxM p lo rest else pure cur

/-- `activeRatPieceAuxM` takes at most `rest.length` ticks. -/
theorem activeRatPieceAuxM_time {i j : ℕ} (cur : RatEnvPiece i j) (lo : ℝ)
    (rest : List (RatEnvPiece i j)) : (activeRatPieceAuxM cur lo rest).time ≤ rest.length := by
  induction rest generalizing cur with
  | nil => simp [activeRatPieceAuxM]
  | cons p rest ih =>
    simp only [activeRatPieceAuxM, time_bind, time_tick, List.length_cons]
    split_ifs
    · have := ih p; omega
    · simp

/-- Exactness of `activeRatPieceAuxM`: on a breakpoint-free subinterval `(lo, hi) ⊆ (a, b)`,
returns a piece `p ∈ env` attaining the exact pointwise minimum over `fam` on `(lo, hi)`. -/
theorem activeRatPieceAuxM_spec {i j : ℕ} {a lo : ℝ} {b hi : WithTop ℝ}
    {fam : List (ℕ × RatFuncDeg i j)} {p0 : RatEnvPiece i j} {rest : List (RatEnvPiece i j)}
    (hval : ValidRatLowerEnv a b fam (p0 :: rest))
    (halo : a ≤ lo) (hhib : hi ≤ b)
    (hnobp : ∀ p ∈ p0 :: rest, p.start ≤ lo ∨ hi ≤ (p.start : WithTop ℝ)) :
    let p := ⟪activeRatPieceAuxM p0 lo rest⟫
    (p.idx, p.fn) ∈ fam ∧
    ∀ h : ℝ, lo < h → (h : WithTop ℝ) < hi → ∀ q ∈ fam, p.fn.eval h ≤ q.2.eval h := by
  obtain ⟨_, hstart0, hinc, _, _, hmem, hmin⟩ := hval
  have hgen : ∀ (k : ℕ) (hk : k < (p0 :: rest).length),
      (p0 :: rest)[k].start ≤ lo →
      let p := ⟪activeRatPieceAuxM (p0 :: rest)[k] lo ((p0 :: rest).drop (k + 1))⟫
      (p.idx, p.fn) ∈ fam ∧
      ∀ h : ℝ, lo < h → (h : WithTop ℝ) < hi → ∀ q ∈ fam, p.fn.eval h ≤ q.2.eval h := by
    intro k
    induction hrem : (p0 :: rest).length - 1 - k generalizing k with
    | zero =>
      intro hk hle
      have hdrop : (p0 :: rest).drop (k + 1) = [] := List.drop_eq_nil_of_le (by omega)
      rw [hdrop, activeRatPieceAuxM, ret_pure]
      refine ⟨hmem _ (List.getElem_mem hk), fun h h1 h2 => ?_⟩
      have hpe : pieceEnd (p0 :: rest) b k = b := by
        unfold pieceEnd
        simp only [show ¬ k + 1 < (p0 :: rest).length by omega, ↓reduceDIte]
      exact (hmin k hk).1 h (hle.trans_lt h1) (hpe.symm ▸ h2.trans_le hhib)
    | succ r ih =>
      intro hk hle
      have hk1 : k + 1 < (p0 :: rest).length := by omega
      have hdrop : (p0 :: rest).drop (k + 1) =
          (p0 :: rest)[k + 1] :: (p0 :: rest).drop (k + 2) := List.drop_eq_getElem_cons hk1
      rw [hdrop, activeRatPieceAuxM, ret_bind]
      by_cases hnext : (p0 :: rest)[k + 1].start ≤ lo
      · simp only [hnext, ↓reduceIte]
        exact ih (k + 1) (by omega) hk1 hnext
      · simp only [hnext, ↓reduceIte, ret_pure]
        have hge : hi ≤ ((p0 :: rest)[k + 1].start : WithTop ℝ) :=
          (hnobp _ (List.getElem_mem hk1)).resolve_left hnext
        refine ⟨hmem _ (List.getElem_mem hk), fun h h1 h2 => ?_⟩
        have hpe : pieceEnd (p0 :: rest) b k = ((p0 :: rest)[k + 1].start : WithTop ℝ) := by
          unfold pieceEnd
          simp only [hk1, ↓reduceDIte]
        exact (hmin k hk).1 h (hle.trans_lt h1) (hpe.symm ▸ h2.trans_le hge)
  have h0 := hgen 0 (by simp) (by simpa using hstart0 ▸ halo)
  simpa only [List.getElem_cons_zero, List.drop_succ_cons, List.drop_zero] using h0

/-- Divide-and-conquer **upper** envelope of `fam` on `(a, b)`, obtained by running
`computeRatLowerEnvM` on the negated family and negating the resulting pieces back. -/
noncomputable def computeRatUpperEnvM {i j : ℕ} (a : ℝ) (b : WithTop ℝ)
    (fam : List (ℕ × RatFuncDeg i j)) : TimeM ℕ (List (RatEnvPiece i j)) := do
  let negFam ← listMapM (fun q => (q.1, q.2.neg)) fam
  let envNeg ← computeRatLowerEnvM a b negFam
  listMapM (fun p => ⟨p.start, p.idx, p.fn.neg⟩) envNeg

/-- Running time of `computeRatUpperEnvM`: $O((i + j) \lambda_{i+j}(m) \log m)$ ticks. -/
theorem computeRatUpperEnvM_time {i j : ℕ} (hij : 1 ≤ i + j) {a : ℝ} {b : WithTop ℝ}
    (hab : (a : WithTop ℝ) < b) (fam : List (ℕ × RatFuncDeg i j))
    (hpos : ∀ q ∈ fam, q.2.PosOn a b) (hnodup : (fam.map Prod.fst).Nodup) :
    (computeRatUpperEnvM a b fam).time ≤
      (4 * (i + j) + 8) * davenportSchinzel (i + j) fam.length * (Nat.clog 2 fam.length + 1) := by
  unfold computeRatUpperEnvM
  simp only [time_bind, listMapM_time, listMapM_ret]
  set negFam := fam.map (fun q => (q.1, q.2.neg))
  have hlen : negFam.length = fam.length := List.length_map _
  have hposN : ∀ q ∈ negFam, q.2.PosOn a b := by
    intro q hq; obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq; exact RatFuncDeg.neg_posOn (hpos r hr)
  have hndN : (negFam.map Prod.fst).Nodup := by
    have : negFam.map Prod.fst = fam.map Prod.fst := by simp [negFam, Function.comp_def]
    rw [this]; exact hnodup
  have ht := computeRatLowerEnvM_time hij hab negFam hposN hndN
  rw [hlen] at ht
  have hlen_env : ⟪computeRatLowerEnvM a b negFam⟫.length ≤
      davenportSchinzel (i + j) fam.length := by
    by_cases hne : fam = []
    · simp [negFam, hne, computeRatLowerEnvM]
    · have hneN : negFam ≠ [] := by simp [negFam, hne]
      have hvalN := computeRatLowerEnvM_spec hab negFam hneN hposN hndN
      simpa [hlen] using validRatLowerEnv_length_le_lambda hposN hndN hvalN
  have hfam_le : fam.length ≤ davenportSchinzel (i + j) fam.length :=
    le_davenportSchinzel hij fam.length
  have hsum : (4 * (i + j) + 6) * davenportSchinzel (i + j) fam.length *
        (Nat.clog 2 fam.length + 1) + 2 * davenportSchinzel (i + j) fam.length ≤
      (4 * (i + j) + 8) * davenportSchinzel (i + j) fam.length * (Nat.clog 2 fam.length + 1) := by
    have h1 : 2 * davenportSchinzel (i + j) fam.length ≤
        2 * davenportSchinzel (i + j) fam.length * (Nat.clog 2 fam.length + 1) :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have h2 : (4 * (i + j) + 6) * davenportSchinzel (i + j) fam.length *
          (Nat.clog 2 fam.length + 1) +
        2 * davenportSchinzel (i + j) fam.length * (Nat.clog 2 fam.length + 1) =
        (4 * (i + j) + 8) * davenportSchinzel (i + j) fam.length * (Nat.clog 2 fam.length + 1) := by
      ring
    omega
  omega

/-- Exactness of `computeRatUpperEnvM`: returns a nonempty envelope of length
$\le \lambda_{i+j}(|fam|)$ such that on any breakpoint-free subinterval `(lo, hi) ⊆ (a, b)`,
`activeRatPieceAuxM` yields a family member attaining the exact pointwise maximum over `fam`. -/
theorem computeRatUpperEnvM_spec {i j : ℕ} {a : ℝ} {b : WithTop ℝ} (hab : (a : WithTop ℝ) < b)
    (fam : List (ℕ × RatFuncDeg i j)) (hne : fam ≠ [])
    (hpos : ∀ q ∈ fam, q.2.PosOn a b) (hnodup : (fam.map Prod.fst).Nodup) :
    let env := ⟪computeRatUpperEnvM a b fam⟫
    env ≠ [] ∧ env.length ≤ davenportSchinzel (i + j) fam.length ∧
    ∀ {lo : ℝ} {hi : WithTop ℝ} (p0 : RatEnvPiece i j) (rest : List (RatEnvPiece i j)),
      env = p0 :: rest → a ≤ lo → hi ≤ b →
      (∀ p ∈ env, p.start ≤ lo ∨ hi ≤ (p.start : WithTop ℝ)) →
      let p := ⟪activeRatPieceAuxM p0 lo rest⟫
      (p.idx, p.fn) ∈ fam ∧
      ∀ h : ℝ, lo < h → (h : WithTop ℝ) < hi → ∀ q ∈ fam, q.2.eval h ≤ p.fn.eval h := by
  unfold computeRatUpperEnvM
  simp only [ret_bind, listMapM_ret]
  set negFam := fam.map (fun q => (q.1, q.2.neg))
  have hneN : negFam ≠ [] := by simp [negFam, hne]
  have hposN : ∀ q ∈ negFam, q.2.PosOn a b := by
    intro q hq; obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq; exact RatFuncDeg.neg_posOn (hpos r hr)
  have hndN : (negFam.map Prod.fst).Nodup := by
    have : negFam.map Prod.fst = fam.map Prod.fst := by simp [negFam, Function.comp_def]
    rw [this]; exact hnodup
  have hvalN := computeRatLowerEnvM_spec hab negFam hneN hposN hndN
  have hlenN : ⟪computeRatLowerEnvM a b negFam⟫.length ≤ davenportSchinzel (i + j) fam.length := by
    simpa [negFam] using validRatLowerEnv_length_le_lambda hposN hndN hvalN
  refine ⟨by intro h; exact hvalN.1 (by simpa using h), by simpa using hlenN,
    fun {lo hi} p0 rest heq halo hhib hnobp => ?_⟩
  cases hE : ⟪computeRatLowerEnvM a b negFam⟫ with
  | nil => rw [hE] at hvalN; exact (hvalN.1 rfl).elim
  | cons q0 qrest =>
    rw [hE] at heq hvalN
    simp only [List.map_cons, List.cons.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    have hact_map : ∀ (cur : RatEnvPiece i j) (xs : List (RatEnvPiece i j)),
        ⟪activeRatPieceAuxM ⟨cur.start, cur.idx, cur.fn.neg⟩ lo
          (xs.map fun p => ⟨p.start, p.idx, p.fn.neg⟩)⟫ =
        let r := ⟪activeRatPieceAuxM cur lo xs⟫
        ⟨r.start, r.idx, r.fn.neg⟩ := by
      intro cur xs
      induction xs generalizing cur with
      | nil => simp [activeRatPieceAuxM]
      | cons x xs ih =>
        simp only [List.map_cons, activeRatPieceAuxM, ret_bind]
        split_ifs
        · exact ih x
        · simp
    rw [hact_map q0 qrest]
    have hnobpN : ∀ p ∈ q0 :: qrest, p.start ≤ lo ∨ hi ≤ (p.start : WithTop ℝ) := fun p hp =>
      hnobp ⟨p.start, p.idx, p.fn.neg⟩ (by rw [hE]; exact List.mem_map.mpr ⟨p, hp, rfl⟩)
    obtain ⟨hmem_r, hmin_r⟩ := activeRatPieceAuxM_spec hvalN halo hhib hnobpN
    set r := ⟪activeRatPieceAuxM q0 lo qrest⟫
    constructor
    · obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hmem_r
      simp only [Prod.mk.injEq] at hqe
      have : (r.idx, r.fn.neg) = q := by
        ext
        · exact hqe.1.symm
        · rw [← hqe.2, RatFuncDeg.neg_neg]
      exact this ▸ hq
    · intro h h1 h2 q hq
      have hle := hmin_r h h1 h2 (q.1, q.2.neg) (List.mem_map.mpr ⟨q, hq, rfl⟩)
      simp only [RatFuncDeg.neg_eval] at hle ⊢
      linarith

end Papers.arxiv_2505_02373
