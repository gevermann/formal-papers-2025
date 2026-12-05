module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Palazzo, Luca Roversi, "Towards a
   Characterization of Two-way Bijections in a Reversible Computational Model",
   arXiv:2506.03382, https://arxiv.org/abs/2506.03382. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_03382.MultiTrackTM
public import Papers.arxiv_2506_03382.SoundnessBounds

import Cslib.Foundations.Data.Polynomial.Monotone
import Mathlib.Algebra.Polynomial.Eval.Irreducible

/-!
# Section 4: `ForNo` is `FPTIME`-Sound (Theorem 3)

This module proves Theorem 3 (`theorem:forno_fptime_sound`,
`fornoCorrect_possibileNuovaVersione.tex:7-9`) of Matteo Palazzo and Luca Roversi
(`arXiv:2506.03382`) under standard Lean axioms: for every term $T \in \mathsf{ForNo}$, if $T$
computes $f : \Sigma^* \to \Sigma^*$, then $f \in \mathsf{FPTIME}$.

Using the finite-register reduction and polynomial dimension bounds from `SoundnessBounds.lean`
and the multi-track primitives from `MultiTrackTM.lean`, we compile any `ForNo` term over `Fin K`
into a polynomial-time deterministic `TuringMachine Sym`.

## Main definitions

- `Papers.arxiv_2506_03382.copyTrack`, `copyRevTrack`, `compilePush`, `compilePop`,
  `compileTerm`, `safePrimPoly`, `topPrimPoly`: multi-track `ForNo`-to-`SubTM` compiler and
  polynomial primitive-budget bounds.

## Main results

- `Papers.arxiv_2506_03382.theorem_3_forno_fptime_sound`: for every `ForNo` term `t` over any
  decidable register type `Reg`, if `t` computes `f : List Sym → List Sym`, then `InFPTIME f`.
- `Papers.arxiv_2506_03382.forNoComputable_imp_inFPTIME`: class-level soundness
  `ForNoComputable f → InFPTIME f`.
-/

public section

open Function Polynomial

namespace Papers.arxiv_2506_03382

/-! ## 1. Loop-Track Copying Primitives `copyTrack` and `copyRevTrack` -/

/-- Non-destructively copy `S src` into `dst` (assuming `S dst = []` and `S tmp = []`, with
`src`, `dst`, `tmp` pairwise distinct). -/
@[expose]
def copyTrack (Ns : ℕ) {NTrk B : ℕ} (src dst tmp : Fin NTrk) : SubTM Ns NTrk B Unit :=
  (SubTM.whileLoop
    ((rawPop Ns src).bind fun vo ↦
      match vo with
      | none => returnVal Ns NTrk B false
      | some v => (rawPush Ns tmp v).bind fun _ ↦ returnVal Ns NTrk B true)).bind fun _ ↦
  SubTM.whileLoop
    ((rawPop Ns tmp).bind fun vo ↦
      match vo with
      | none => returnVal Ns NTrk B false
      | some v => (rawPush Ns src v).bind fun _ ↦
          (rawPush Ns dst v).bind fun _ ↦ returnVal Ns NTrk B true)

theorem copyTrack_bounded (Ns : ℕ) {NTrk B : ℕ} {src dst tmp : Fin NTrk}
    (hsd : src ≠ dst) (hst : src ≠ tmp) (hdt : dst ≠ tmp)
    (S : Fin NTrk → List (Fin B)) (hdst : S dst = []) (htmp : S tmp = [])
    {M : ℕ} (hM : (S src).length ≤ M) (L : ℕ) :
    BoundedTrackRun (copyTrack Ns src dst tmp) (7 * M + 4) S L ()
      (Function.update S dst (S src)) := by
  let l₀ := S src
  let pass1Body : SubTM Ns NTrk B Bool :=
    (rawPop Ns src).bind fun vo ↦
      match vo with
      | none => returnVal Ns NTrk B false
      | some v => (rawPush Ns tmp v).bind fun _ ↦ returnVal Ns NTrk B true
  have hpass1 : ∀ (rem acc : List (Fin B)) (L₁ : ℕ),
      BoundedTrackRun (SubTM.whileLoop pass1Body) (rem.length * 3 + 2)
        (Function.update (Function.update S src rem) tmp acc) L₁ ()
        (Function.update (Function.update S src []) tmp (rem.reverse ++ acc)) := by
    intro rem
    induction rem with
    | nil =>
      intro acc L₁ hwf
      let S₀ := Function.update (Function.update S src []) tmp acc
      have hsrc0 : S₀ src = [] := by simp [S₀, Function.update_of_ne hst]
      have hEq : Function.update S₀ src [] = S₀ := by
        funext t
        by_cases ht : t = src
        · subst ht; simp [hsrc0]
        · simp [Function.update_of_ne ht]
      have hpop : BoundedTrackRun (rawPop Ns src) 1 S₀ L₁ none S₀ := by
        have hp := rawPop_bounded Ns src S₀ L₁
        rw [hsrc0, List.head?_nil, List.tail_nil, hEq] at hp
        exact hp
      have hbody : BoundedTrackRun pass1Body 2 S₀ L₁ false S₀ :=
        BoundedTrackRun.bind_le hpop (fun L₂ ↦ returnVal_bounded Ns false S₀ L₂)
      rcases hbody hwf with ⟨L₂, st, hwf₂, hL₂, hst', hy⟩
      exact ⟨L₂, st, hwf₂, hL₂, hst', SubTM.whileLoop_exit hy⟩
    | cons v tl ih =>
      intro acc L₁ hwf
      let S₀ := Function.update (Function.update S src (v :: tl)) tmp acc
      have hsrc0 : S₀ src = v :: tl := by simp [S₀, Function.update_of_ne hst]
      have htmp0 : S₀ tmp = acc := by simp [S₀]
      let S₁ := Function.update S₀ src tl
      have htmp1 : S₁ tmp = acc := by simp [S₁, Function.update_of_ne hst.symm, htmp0]
      let S₂ := Function.update S₁ tmp (v :: acc)
      have hS₂eq : S₂ = Function.update (Function.update S src tl) tmp (v :: acc) := by
        funext t
        by_cases ht1 : t = tmp
        · subst ht1; simp [S₂]
        · by_cases ht2 : t = src
          · subst ht2; simp [S₂, S₁, Function.update_of_ne ht1]
          · simp [S₂, S₁, S₀, Function.update_of_ne ht1, Function.update_of_ne ht2]
      have hpop : BoundedTrackRun (rawPop Ns src) 1 S₀ L₁ (some v) S₁ := by
        have hp := rawPop_bounded Ns src S₀ L₁
        rw [hsrc0, List.head?_cons, List.tail_cons] at hp
        exact hp
      have hbody : BoundedTrackRun pass1Body 3 S₀ L₁ true S₂ :=
        BoundedTrackRun.bind_le (P₂ := 2) hpop fun L₂ ↦
          BoundedTrackRun.bind_le (P := 2)
            (by
              have hp := rawPush_bounded Ns tmp v S₁ L₂
              rw [htmp1] at hp
              exact hp)
            (fun L₃ ↦ returnVal_bounded Ns true S₂ L₃)
      rcases hbody hwf with ⟨Lm, st₁, hwfm, hLm, hst₁, hy₁⟩
      rw [hS₂eq] at hwfm hy₁
      rcases ih (v :: acc) Lm hwfm with ⟨L₂, st₂, hwf₂, hL₂, hst₂, hy₂⟩
      let Prest := tl.length * 3 + 2
      have hPeq : (v :: tl).length * 3 + 2 = 3 + Prest := by simp [Prest, Nat.succ_mul]; omega
      have hrev : (v :: tl).reverse ++ acc = tl.reverse ++ (v :: acc) := by
        simp [List.reverse_cons, List.append_assoc]
      rw [hrev, hPeq]
      refine ⟨L₂, st₁ + st₂, hwf₂, by omega, ?_,
        (SubTM.whileLoop_continue hy₁).trans hy₂⟩
      have hb₁ : st₁ ≤ 3 * (2 * (L₁ + (3 + Prest)) + 1) :=
        hst₁.trans (Nat.mul_le_mul_left 3 (by omega))
      have hb₂ : st₂ ≤ Prest * (2 * (L₁ + (3 + Prest)) + 1) :=
        hst₂.trans (Nat.mul_le_mul_left Prest (by omega))
      calc st₁ + st₂
          ≤ 3 * (2 * (L₁ + (3 + Prest)) + 1) + Prest * (2 * (L₁ + (3 + Prest)) + 1) :=
            Nat.add_le_add hb₁ hb₂
        _ = (3 + Prest) * (2 * (L₁ + (3 + Prest)) + 1) := (Nat.add_mul _ _ _).symm
  let pass2Body : SubTM Ns NTrk B Bool :=
    (rawPop Ns tmp).bind fun vo ↦
      match vo with
      | none => returnVal Ns NTrk B false
      | some v => (rawPush Ns src v).bind fun _ ↦
          (rawPush Ns dst v).bind fun _ ↦ returnVal Ns NTrk B true
  have hpass2 : ∀ (rem acc : List (Fin B)) (L₁ : ℕ),
      BoundedTrackRun (SubTM.whileLoop pass2Body) (rem.length * 4 + 2)
        (Function.update (Function.update (Function.update S src acc) dst acc) tmp rem) L₁ ()
        (Function.update (Function.update (Function.update S src (rem.reverse ++ acc))
          dst (rem.reverse ++ acc)) tmp []) := by
    intro rem
    induction rem with
    | nil =>
      intro acc L₁ hwf
      let S₀ := Function.update (Function.update (Function.update S src acc) dst acc) tmp []
      have htmp0 : S₀ tmp = [] := by simp [S₀]
      have hEq : Function.update S₀ tmp [] = S₀ := by
        funext t
        by_cases ht : t = tmp
        · subst ht; simp [htmp0]
        · simp [Function.update_of_ne ht]
      have hpop : BoundedTrackRun (rawPop Ns tmp) 1 S₀ L₁ none S₀ := by
        have hp := rawPop_bounded Ns tmp S₀ L₁
        rw [htmp0, List.head?_nil, List.tail_nil, hEq] at hp
        exact hp
      have hbody : BoundedTrackRun pass2Body 2 S₀ L₁ false S₀ :=
        BoundedTrackRun.bind_le hpop (fun L₂ ↦ returnVal_bounded Ns false S₀ L₂)
      rcases hbody hwf with ⟨L₂, st, hwf₂, hL₂, hst', hy⟩
      dsimp only [List.reverse_nil, List.nil_append]
      exact ⟨L₂, st, hwf₂, hL₂, hst', SubTM.whileLoop_exit hy⟩
    | cons v tl ih =>
      intro acc L₁ hwf
      let S₀ := Function.update (Function.update (Function.update S src acc) dst acc)
        tmp (v :: tl)
      have htmp0 : S₀ tmp = v :: tl := by simp [S₀]
      let S₁ := Function.update S₀ tmp tl
      have hsrc1 : S₁ src = acc := by
        simp [S₁, S₀, Function.update_of_ne hst, Function.update_of_ne hsd]
      let S₂ := Function.update S₁ src (v :: acc)
      have hdst2 : S₂ dst = acc := by
        simp [S₂, S₁, S₀, Function.update_of_ne hsd.symm, Function.update_of_ne hdt]
      let S₃ := Function.update S₂ dst (v :: acc)
      have hS₃eq : S₃ = Function.update (Function.update
          (Function.update S src (v :: acc)) dst (v :: acc)) tmp tl := by
        funext t
        by_cases ht1 : t = tmp
        · subst ht1
          simp [S₃, S₂, S₁, Function.update_of_ne hdt.symm, Function.update_of_ne hst.symm]
        · by_cases ht2 : t = dst
          · subst ht2; simp [S₃, Function.update_of_ne ht1]
          · by_cases ht3 : t = src
            · subst ht3; simp [S₃, S₂, Function.update_of_ne ht1, Function.update_of_ne ht2]
            · simp [S₃, S₂, S₁, S₀, Function.update_of_ne ht1, Function.update_of_ne ht2,
                Function.update_of_ne ht3]
      have hpop : BoundedTrackRun (rawPop Ns tmp) 1 S₀ L₁ (some v) S₁ := by
        have hp := rawPop_bounded Ns tmp S₀ L₁
        rw [htmp0, List.head?_cons, List.tail_cons] at hp
        exact hp
      have hbody : BoundedTrackRun pass2Body 4 S₀ L₁ true S₃ :=
        BoundedTrackRun.bind_le (P₂ := 3) hpop fun L₂ ↦
          BoundedTrackRun.bind_le (P₂ := 2) (P := 3)
            (by
              have hp := rawPush_bounded Ns src v S₁ L₂
              rw [hsrc1] at hp
              exact hp)
            fun L₃ ↦
              BoundedTrackRun.bind_le (P := 2)
                (by
                  have hp := rawPush_bounded Ns dst v S₂ L₃
                  rw [hdst2] at hp
                  exact hp)
                (fun L₄ ↦ returnVal_bounded Ns true S₃ L₄)
      rcases hbody hwf with ⟨Lm, st₁, hwfm, hLm, hst₁, hy₁⟩
      rw [hS₃eq] at hwfm hy₁
      rcases ih (v :: acc) Lm hwfm with ⟨L₂, st₂, hwf₂, hL₂, hst₂, hy₂⟩
      let Prest := tl.length * 4 + 2
      have hPeq : (v :: tl).length * 4 + 2 = 4 + Prest := by simp [Prest, Nat.succ_mul]; omega
      have hrev : (v :: tl).reverse ++ acc = tl.reverse ++ (v :: acc) := by
        simp [List.reverse_cons, List.append_assoc]
      rw [hrev, hPeq]
      refine ⟨L₂, st₁ + st₂, hwf₂, by omega, ?_,
        (SubTM.whileLoop_continue hy₁).trans hy₂⟩
      have hb₁ : st₁ ≤ 4 * (2 * (L₁ + (4 + Prest)) + 1) :=
        hst₁.trans (Nat.mul_le_mul_left 4 (by omega))
      have hb₂ : st₂ ≤ Prest * (2 * (L₁ + (4 + Prest)) + 1) :=
        hst₂.trans (Nat.mul_le_mul_left Prest (by omega))
      calc st₁ + st₂
          ≤ 4 * (2 * (L₁ + (4 + Prest)) + 1) + Prest * (2 * (L₁ + (4 + Prest)) + 1) :=
            Nat.add_le_add hb₁ hb₂
        _ = (4 + Prest) * (2 * (L₁ + (4 + Prest)) + 1) := (Nat.add_mul _ _ _).symm
  have hInitEq : Function.update (Function.update S src l₀) tmp [] = S := by
    funext t
    by_cases ht1 : t = tmp
    · subst ht1; simp [htmp]
    · by_cases ht2 : t = src
      · subst ht2; simp [l₀, Function.update_of_ne ht1]
      · simp [Function.update_of_ne ht1, Function.update_of_ne ht2]
  have hMidEq : Function.update (Function.update S src []) tmp (l₀.reverse ++ []) =
      Function.update (Function.update (Function.update S src []) dst []) tmp l₀.reverse := by
    funext t
    by_cases ht1 : t = tmp
    · subst ht1; simp
    · by_cases ht2 : t = dst
      · subst ht2; simp [Function.update_of_ne ht1, Function.update_of_ne hsd.symm, hdst]
      · by_cases ht3 : t = src
        · subst ht3; simp [Function.update_of_ne ht1, Function.update_of_ne ht2]
        · simp [Function.update_of_ne ht1, Function.update_of_ne ht2, Function.update_of_ne ht3]
  have hEndEq : Function.update (Function.update
      (Function.update S src (l₀.reverse.reverse ++ []))
      dst (l₀.reverse.reverse ++ [])) tmp [] = Function.update S dst l₀ := by
    funext t
    by_cases ht1 : t = tmp
    · subst ht1; simp [Function.update_of_ne hdt.symm, htmp]
    · by_cases ht2 : t = dst
      · subst ht2; simp [Function.update_of_ne ht1]
      · by_cases ht3 : t = src
        · subst ht3; simp [Function.update_of_ne ht1, Function.update_of_ne ht2, l₀]
        · simp [Function.update_of_ne ht1, Function.update_of_ne ht2, Function.update_of_ne ht3]
  have hp1 : BoundedTrackRun (SubTM.whileLoop pass1Body) (l₀.length * 3 + 2) S L ()
      (Function.update (Function.update (Function.update S src []) dst []) tmp l₀.reverse) := by
    have h := hpass1 l₀ [] L
    rw [hInitEq, hMidEq] at h
    exact h
  have hp2 : ∀ L₁, BoundedTrackRun (SubTM.whileLoop pass2Body) (l₀.length * 4 + 2)
      (Function.update (Function.update (Function.update S src []) dst []) tmp l₀.reverse) L₁ ()
      (Function.update S dst l₀) := fun L₁ ↦ by
    have h := hpass2 l₀.reverse [] L₁
    rw [hEndEq, List.length_reverse] at h
    exact h
  exact BoundedTrackRun.bind_le hp1 hp2 (by dsimp only [l₀]; omega)

/-- Non-destructively copy `(S src).reverse` into `dst` (assuming `S dst = []` and `S tmp = []`).
-/
@[expose]
def copyRevTrack (Ns : ℕ) {NTrk B : ℕ} (src dst tmp : Fin NTrk) : SubTM Ns NTrk B Unit :=
  (SubTM.whileLoop
    ((rawPop Ns src).bind fun vo ↦
      match vo with
      | none => returnVal Ns NTrk B false
      | some v => (rawPush Ns tmp v).bind fun _ ↦
          (rawPush Ns dst v).bind fun _ ↦ returnVal Ns NTrk B true)).bind fun _ ↦
  SubTM.whileLoop
    ((rawPop Ns tmp).bind fun vo ↦
      match vo with
      | none => returnVal Ns NTrk B false
      | some v => (rawPush Ns src v).bind fun _ ↦ returnVal Ns NTrk B true)

theorem copyRevTrack_bounded (Ns : ℕ) {NTrk B : ℕ} {src dst tmp : Fin NTrk}
    (hsd : src ≠ dst) (hst : src ≠ tmp) (hdt : dst ≠ tmp)
    (S : Fin NTrk → List (Fin B)) (hdst : S dst = []) (htmp : S tmp = [])
    {M : ℕ} (hM : (S src).length ≤ M) (L : ℕ) :
    BoundedTrackRun (copyRevTrack Ns src dst tmp) (7 * M + 4) S L ()
      (Function.update S dst (S src).reverse) := by
  let l₀ := S src
  let pass1Body : SubTM Ns NTrk B Bool :=
    (rawPop Ns src).bind fun vo ↦
      match vo with
      | none => returnVal Ns NTrk B false
      | some v => (rawPush Ns tmp v).bind fun _ ↦
          (rawPush Ns dst v).bind fun _ ↦ returnVal Ns NTrk B true
  have hpass1 : ∀ (rem acc : List (Fin B)) (L₁ : ℕ),
      BoundedTrackRun (SubTM.whileLoop pass1Body) (rem.length * 4 + 2)
        (Function.update (Function.update (Function.update S src rem) dst acc) tmp acc) L₁ ()
        (Function.update (Function.update (Function.update S src [])
          dst (rem.reverse ++ acc)) tmp (rem.reverse ++ acc)) := by
    intro rem
    induction rem with
    | nil =>
      intro acc L₁ hwf
      let S₀ := Function.update (Function.update (Function.update S src []) dst acc) tmp acc
      have hsrc0 : S₀ src = [] := by
        simp [S₀, Function.update_of_ne hst, Function.update_of_ne hsd]
      have hEq : Function.update S₀ src [] = S₀ := by
        funext t
        by_cases ht : t = src
        · subst ht; simp [hsrc0]
        · simp [Function.update_of_ne ht]
      have hpop : BoundedTrackRun (rawPop Ns src) 1 S₀ L₁ none S₀ := by
        have hp := rawPop_bounded Ns src S₀ L₁
        rw [hsrc0, List.head?_nil, List.tail_nil, hEq] at hp
        exact hp
      have hbody : BoundedTrackRun pass1Body 2 S₀ L₁ false S₀ :=
        BoundedTrackRun.bind_le hpop (fun L₂ ↦ returnVal_bounded Ns false S₀ L₂)
      rcases hbody hwf with ⟨L₂, st, hwf₂, hL₂, hst', hy⟩
      dsimp only [List.reverse_nil, List.nil_append]
      exact ⟨L₂, st, hwf₂, hL₂, hst', SubTM.whileLoop_exit hy⟩
    | cons v tl ih =>
      intro acc L₁ hwf
      let S₀ := Function.update (Function.update (Function.update S src (v :: tl)) dst acc)
        tmp acc
      have hsrc0 : S₀ src = v :: tl := by
        simp [S₀, Function.update_of_ne hst, Function.update_of_ne hsd]
      let S₁ := Function.update S₀ src tl
      have htmp1 : S₁ tmp = acc := by simp [S₁, S₀, Function.update_of_ne hst.symm]
      let S₂ := Function.update S₁ tmp (v :: acc)
      have hdst2 : S₂ dst = acc := by
        simp [S₂, S₁, S₀, Function.update_of_ne hdt, Function.update_of_ne hsd.symm]
      let S₃ := Function.update S₂ dst (v :: acc)
      have hS₃eq : S₃ = Function.update (Function.update
          (Function.update S src tl) dst (v :: acc)) tmp (v :: acc) := by
        funext t
        by_cases ht1 : t = tmp
        · subst ht1; simp [S₃, S₂, Function.update_of_ne hdt.symm]
        · by_cases ht2 : t = dst
          · subst ht2; simp [S₃, Function.update_of_ne ht1]
          · by_cases ht3 : t = src
            · subst ht3; simp [S₃, S₂, S₁, Function.update_of_ne ht1, Function.update_of_ne ht2]
            · simp [S₃, S₂, S₁, S₀, Function.update_of_ne ht1, Function.update_of_ne ht2,
                Function.update_of_ne ht3]
      have hpop : BoundedTrackRun (rawPop Ns src) 1 S₀ L₁ (some v) S₁ := by
        have hp := rawPop_bounded Ns src S₀ L₁
        rw [hsrc0, List.head?_cons, List.tail_cons] at hp
        exact hp
      have hbody : BoundedTrackRun pass1Body 4 S₀ L₁ true S₃ :=
        BoundedTrackRun.bind_le (P₂ := 3) hpop fun L₂ ↦
          BoundedTrackRun.bind_le (P₂ := 2) (P := 3)
            (by
              have hp := rawPush_bounded Ns tmp v S₁ L₂
              rw [htmp1] at hp
              exact hp)
            fun L₃ ↦
              BoundedTrackRun.bind_le (P := 2)
                (by
                  have hp := rawPush_bounded Ns dst v S₂ L₃
                  rw [hdst2] at hp
                  exact hp)
                (fun L₄ ↦ returnVal_bounded Ns true S₃ L₄)
      rcases hbody hwf with ⟨Lm, st₁, hwfm, hLm, hst₁, hy₁⟩
      rw [hS₃eq] at hwfm hy₁
      rcases ih (v :: acc) Lm hwfm with ⟨L₂, st₂, hwf₂, hL₂, hst₂, hy₂⟩
      let Prest := tl.length * 4 + 2
      have hPeq : (v :: tl).length * 4 + 2 = 4 + Prest := by simp [Prest, Nat.succ_mul]; omega
      have hrev : (v :: tl).reverse ++ acc = tl.reverse ++ (v :: acc) := by
        simp [List.reverse_cons, List.append_assoc]
      rw [hrev, hPeq]
      refine ⟨L₂, st₁ + st₂, hwf₂, by omega, ?_,
        (SubTM.whileLoop_continue hy₁).trans hy₂⟩
      have hb₁ : st₁ ≤ 4 * (2 * (L₁ + (4 + Prest)) + 1) :=
        hst₁.trans (Nat.mul_le_mul_left 4 (by omega))
      have hb₂ : st₂ ≤ Prest * (2 * (L₁ + (4 + Prest)) + 1) :=
        hst₂.trans (Nat.mul_le_mul_left Prest (by omega))
      calc st₁ + st₂
          ≤ 4 * (2 * (L₁ + (4 + Prest)) + 1) + Prest * (2 * (L₁ + (4 + Prest)) + 1) :=
            Nat.add_le_add hb₁ hb₂
        _ = (4 + Prest) * (2 * (L₁ + (4 + Prest)) + 1) := (Nat.add_mul _ _ _).symm
  let S_mid := Function.update S dst l₀.reverse
  let pass2Body : SubTM Ns NTrk B Bool :=
    (rawPop Ns tmp).bind fun vo ↦
      match vo with
      | none => returnVal Ns NTrk B false
      | some v => (rawPush Ns src v).bind fun _ ↦ returnVal Ns NTrk B true
  have hpass2 : ∀ (rem acc : List (Fin B)) (L₁ : ℕ),
      BoundedTrackRun (SubTM.whileLoop pass2Body) (rem.length * 3 + 2)
        (Function.update (Function.update S_mid src acc) tmp rem) L₁ ()
        (Function.update (Function.update S_mid src (rem.reverse ++ acc)) tmp []) := by
    intro rem
    induction rem with
    | nil =>
      intro acc L₁ hwf
      let S₀ := Function.update (Function.update S_mid src acc) tmp []
      have htmp0 : S₀ tmp = [] := by simp [S₀]
      have hEq : Function.update S₀ tmp [] = S₀ := by
        funext t
        by_cases ht : t = tmp
        · subst ht; simp [htmp0]
        · simp [Function.update_of_ne ht]
      have hpop : BoundedTrackRun (rawPop Ns tmp) 1 S₀ L₁ none S₀ := by
        have hp := rawPop_bounded Ns tmp S₀ L₁
        rw [htmp0, List.head?_nil, List.tail_nil, hEq] at hp
        exact hp
      have hbody : BoundedTrackRun pass2Body 2 S₀ L₁ false S₀ :=
        BoundedTrackRun.bind_le hpop (fun L₂ ↦ returnVal_bounded Ns false S₀ L₂)
      rcases hbody hwf with ⟨L₂, st, hwf₂, hL₂, hst', hy⟩
      dsimp only [List.reverse_nil, List.nil_append]
      exact ⟨L₂, st, hwf₂, hL₂, hst', SubTM.whileLoop_exit hy⟩
    | cons v tl ih =>
      intro acc L₁ hwf
      let S₀ := Function.update (Function.update S_mid src acc) tmp (v :: tl)
      have htmp0 : S₀ tmp = v :: tl := by simp [S₀]
      let S₁ := Function.update S₀ tmp tl
      have hsrc1 : S₁ src = acc := by simp [S₁, S₀, Function.update_of_ne hst]
      let S₂ := Function.update S₁ src (v :: acc)
      have hS₂eq : S₂ = Function.update (Function.update S_mid src (v :: acc)) tmp tl := by
        funext t
        by_cases ht1 : t = tmp
        · subst ht1; simp [S₂, S₁, Function.update_of_ne hst.symm]
        · by_cases ht2 : t = src
          · subst ht2; simp [S₂, Function.update_of_ne ht1]
          · simp [S₂, S₁, S₀, Function.update_of_ne ht1, Function.update_of_ne ht2]
      have hpop : BoundedTrackRun (rawPop Ns tmp) 1 S₀ L₁ (some v) S₁ := by
        have hp := rawPop_bounded Ns tmp S₀ L₁
        rw [htmp0, List.head?_cons, List.tail_cons] at hp
        exact hp
      have hbody : BoundedTrackRun pass2Body 3 S₀ L₁ true S₂ :=
        BoundedTrackRun.bind_le (P₂ := 2) hpop fun L₂ ↦
          BoundedTrackRun.bind_le (P := 2)
            (by
              have hp := rawPush_bounded Ns src v S₁ L₂
              rw [hsrc1] at hp
              exact hp)
            (fun L₃ ↦ returnVal_bounded Ns true S₂ L₃)
      rcases hbody hwf with ⟨Lm, st₁, hwfm, hLm, hst₁, hy₁⟩
      rw [hS₂eq] at hwfm hy₁
      rcases ih (v :: acc) Lm hwfm with ⟨L₂, st₂, hwf₂, hL₂, hst₂, hy₂⟩
      let Prest := tl.length * 3 + 2
      have hPeq : (v :: tl).length * 3 + 2 = 3 + Prest := by simp [Prest, Nat.succ_mul]; omega
      have hrev : (v :: tl).reverse ++ acc = tl.reverse ++ (v :: acc) := by
        simp [List.reverse_cons, List.append_assoc]
      rw [hrev, hPeq]
      refine ⟨L₂, st₁ + st₂, hwf₂, by omega, ?_,
        (SubTM.whileLoop_continue hy₁).trans hy₂⟩
      have hb₁ : st₁ ≤ 3 * (2 * (L₁ + (3 + Prest)) + 1) :=
        hst₁.trans (Nat.mul_le_mul_left 3 (by omega))
      have hb₂ : st₂ ≤ Prest * (2 * (L₁ + (3 + Prest)) + 1) :=
        hst₂.trans (Nat.mul_le_mul_left Prest (by omega))
      calc st₁ + st₂
          ≤ 3 * (2 * (L₁ + (3 + Prest)) + 1) + Prest * (2 * (L₁ + (3 + Prest)) + 1) :=
            Nat.add_le_add hb₁ hb₂
        _ = (3 + Prest) * (2 * (L₁ + (3 + Prest)) + 1) := (Nat.add_mul _ _ _).symm
  have hInitEq :
      Function.update (Function.update (Function.update S src l₀) dst []) tmp [] = S := by
    funext t
    by_cases ht1 : t = tmp
    · subst ht1; simp [htmp]
    · by_cases ht2 : t = dst
      · subst ht2; simp [Function.update_of_ne ht1, hdst]
      · by_cases ht3 : t = src
        · subst ht3; simp [Function.update_of_ne ht1, Function.update_of_ne ht2, l₀]
        · simp [Function.update_of_ne ht1, Function.update_of_ne ht2, Function.update_of_ne ht3]
  have hMidEq :
      Function.update (Function.update (Function.update S src [])
        dst (l₀.reverse ++ [])) tmp (l₀.reverse ++ []) =
      Function.update (Function.update S_mid src []) tmp l₀.reverse := by
    funext t
    by_cases ht1 : t = tmp
    · subst ht1; simp
    · by_cases ht2 : t = src
      · subst ht2; simp [Function.update_of_ne ht1, S_mid, Function.update_of_ne hsd]
      · by_cases ht3 : t = dst
        · subst ht3; simp [Function.update_of_ne ht1, Function.update_of_ne ht2, S_mid]
        · simp [Function.update_of_ne ht1, Function.update_of_ne ht2, Function.update_of_ne ht3,
            S_mid]
  have hEndEq :
      Function.update (Function.update S_mid src (l₀.reverse.reverse ++ [])) tmp [] = S_mid := by
    funext t
    by_cases ht1 : t = tmp
    · subst ht1; simp [S_mid, Function.update_of_ne hdt.symm, htmp]
    · by_cases ht2 : t = src
      · subst ht2; simp [Function.update_of_ne ht1, S_mid, Function.update_of_ne hsd, l₀]
      · simp [Function.update_of_ne ht1, Function.update_of_ne ht2]
  have hp1 : BoundedTrackRun (SubTM.whileLoop pass1Body) (l₀.length * 4 + 2) S L ()
      (Function.update (Function.update S_mid src []) tmp l₀.reverse) := by
    have h := hpass1 l₀ [] L
    rw [hInitEq, hMidEq] at h
    exact h
  have hp2 : ∀ L₁, BoundedTrackRun (SubTM.whileLoop pass2Body) (l₀.length * 3 + 2)
      (Function.update (Function.update S_mid src []) tmp l₀.reverse) L₁ () S_mid := fun L₁ ↦ by
    have h := hpass2 l₀.reverse [] L₁
    rw [hEndEq, List.length_reverse] at h
    exact h
  exact BoundedTrackRun.bind_le hp1 hp2 (by dsimp only [l₀]; omega)

/-! ## 2. Encoding `ForNo` States on Tracks and Compiling Terms -/

section Compiler

/-- Total number of multi-track tape tracks `K + 1 + 2 * D` for `K` registers, 1 error counter, and
loop nesting depth `D`. -/
abbrev nTrkOf (K D : ℕ) : ℕ := K + 1 + 2 * D

/-- Track index corresponding to register `r : Fin K`. -/
@[expose]
def regTrk (K D : ℕ) (r : Fin K) : Fin (nTrkOf K D) :=
  ⟨r.val, by dsimp only [nTrkOf]; omega⟩

/-- Track index storing the unary error counter. -/
@[expose]
def errTrk (K D : ℕ) : Fin (nTrkOf K D) :=
  ⟨K, by dsimp only [nTrkOf]; omega⟩

/-- Loop-driver snapshot track at nesting depth `d < D`. -/
@[expose]
def drvTrk (K D d : ℕ) (hd : d < D) : Fin (nTrkOf K D) :=
  ⟨K + 1 + 2 * d, by dsimp only [nTrkOf]; omega⟩

/-- Scratch reversal track at nesting depth `d < D`. -/
@[expose]
def tmpTrk (K D d : ℕ) (hd : d < D) : Fin (nTrkOf K D) :=
  ⟨K + 1 + 2 * d + 1, by dsimp only [nTrkOf]; omega⟩

/-- Map a `Stack` of natural numbers to `List (Fin B)`, clamping entries `≥ B` to `0` (unused under
`StateBoundedVal B`). -/
@[expose]
def stackToFin {B : ℕ} (hB : 0 < B) (s : Stack) : List (Fin B) :=
  s.map fun n ↦ if hn : n < B then ⟨n, hn⟩ else ⟨0, hB⟩

@[simp]
private theorem length_stackToFin {B : ℕ} (hB : 0 < B) (s : Stack) :
    (stackToFin hB s).length = s.length :=
  List.length_map _

@[simp]
private theorem stackToFin_nil {B : ℕ} (hB : 0 < B) :
    stackToFin hB [] = [] :=
  rfl

@[simp]
private theorem stackToFin_cons_of_lt {B : ℕ} (hB : 0 < B) {n : ℕ} (hn : n < B) (s : Stack) :
    stackToFin hB (n :: s) = ⟨n, hn⟩ :: stackToFin hB s := by
  simp [stackToFin, hn]

private theorem stackToFin_encodeWord {Sym : Type*} [Fintype Sym] {B : ℕ} (hB : 0 < B)
    (hSymB : Fintype.card Sym ≤ B) (enc : Encoding Sym) (w : List Sym) :
    stackToFin hB (encodeWord enc w) =
      w.map fun a ↦ ⟨(enc a).val, (enc a).isLt.trans_le hSymB⟩ := by
  induction w with
  | nil => rfl
  | cons a tl ih =>
    rw [encodeWord_cons, stackToFin_cons_of_lt hB ((enc a).isLt.trans_le hSymB), ih]
    rfl

private theorem head?_stackToFin {B : ℕ} (hB : 0 < B) {s : Stack}
    (hs : ∀ v ∈ s, v < B) (n : ℕ) (hn : n < B) :
    ((stackToFin hB s).head? = some ⟨n, hn⟩) ↔ (s.head? = some n) := by
  cases s with
  | nil => simp
  | cons m tl =>
    have hm : m < B := hs m (.head _)
    simp [stackToFin, hm, Fin.ext_iff]

/-- Build the multi-track assignment corresponding to `ω : State (Fin K)` together with active loop
scratch assignment `scratch : Fin (2 * D) → List (Fin B)`. -/
@[expose]
def encodeStateTracks {K D B : ℕ} (hB : 0 < B) (ω : State (Fin K))
    (scratch : Fin (2 * D) → List (Fin B)) : Fin (nTrkOf K D) → List (Fin B) :=
  fun t ↦
    if htK : t.val < K then
      stackToFin hB (ω.1 ⟨t.val, htK⟩)
    else if _htEq : t.val = K then
      List.replicate ω.2 ⟨0, hB⟩
    else
      scratch ⟨t.val - (K + 1), by have : t.val < K + 1 + 2 * D := t.isLt; omega⟩

private theorem encodeStateTracks_reg {K D B : ℕ} (hB : 0 < B) (ω : State (Fin K))
    (scratch : Fin (2 * D) → List (Fin B)) (r : Fin K) :
    encodeStateTracks hB ω scratch (regTrk K D r) = stackToFin hB (ω.1 r) := by
  simp [encodeStateTracks, regTrk, r.isLt]

private theorem encodeStateTracks_err {K D B : ℕ} (hB : 0 < B) (ω : State (Fin K))
    (scratch : Fin (2 * D) → List (Fin B)) :
    encodeStateTracks hB ω scratch (errTrk K D) = List.replicate ω.2 ⟨0, hB⟩ := by
  simp [encodeStateTracks, errTrk]

private theorem encodeStateTracks_drv {K D B : ℕ} (hB : 0 < B) (ω : State (Fin K))
    (scratch : Fin (2 * D) → List (Fin B)) (d : ℕ) (hd : d < D) :
    encodeStateTracks hB ω scratch (drvTrk K D d hd) = scratch ⟨2 * d, by omega⟩ := by
  have h1 : ¬ (K + 1 + 2 * d < K) := by omega
  have h2 : K + 1 + 2 * d ≠ K := by omega
  have h3 : K + 1 + 2 * d - (K + 1) = 2 * d := by omega
  simp [encodeStateTracks, drvTrk, h1, h2, h3]

private theorem encodeStateTracks_tmp {K D B : ℕ} (hB : 0 < B) (ω : State (Fin K))
    (scratch : Fin (2 * D) → List (Fin B)) (d : ℕ) (hd : d < D) :
    encodeStateTracks hB ω scratch (tmpTrk K D d hd) = scratch ⟨2 * d + 1, by omega⟩ := by
  have h1 : ¬ (K + 1 + 2 * d + 1 < K) := by omega
  have h2 : K + 1 + 2 * d + 1 ≠ K := by omega
  have h3 : K + 1 + 2 * d + 1 - (K + 1) = 2 * d + 1 := by omega
  simp [encodeStateTracks, tmpTrk, h1, h2, h3]

private theorem update_encodeStateTracks_reg {K D B : ℕ} (hB : 0 < B) (φ : Store (Fin K))
    (c : ℕ) (scratch : Fin (2 * D) → List (Fin B)) (r : Fin K) (s : Stack) :
    Function.update (encodeStateTracks hB (φ, c) scratch) (regTrk K D r) (stackToFin hB s) =
      encodeStateTracks hB (Function.update φ r s, c) scratch := by
  funext t
  by_cases ht : t = regTrk K D r
  · subst ht; simp [encodeStateTracks_reg]
  · simp only [Function.update_of_ne ht, encodeStateTracks]
    split_ifs with htK
    · have hne : (⟨t.val, htK⟩ : Fin K) ≠ r :=
        fun h ↦ ht (Fin.ext (congrArg (fun x : Fin K ↦ x.val) h))
      simp [Function.update_of_ne hne]
    · rfl
    · rfl

private theorem update_encodeStateTracks_err {K D B : ℕ} (hB : 0 < B) (φ : Store (Fin K))
    (c c' : ℕ) (scratch : Fin (2 * D) → List (Fin B)) :
    Function.update (encodeStateTracks hB (φ, c) scratch) (errTrk K D)
      (List.replicate c' ⟨0, hB⟩) = encodeStateTracks hB (φ, c') scratch := by
  funext t
  by_cases ht : t = errTrk K D
  · subst ht; simp [encodeStateTracks_err]
  · simp only [Function.update_of_ne ht, encodeStateTracks]
    split_ifs with htK hEq
    · rfl
    · exact False.elim (ht (Fin.ext hEq))
    · rfl

/-- Simulate `PUSH[n] r` (`n < B`) in `P ≤ 6` primitive units. -/
@[expose]
def compilePush {Ns K D B : ℕ} (hB : 0 < B) (n : Fin B) (r : Fin K) :
    SubTM Ns (nTrkOf K D) B Unit :=
  (rawPop Ns (errTrk K D)).bind fun eo ↦
    match eo with
    | none => rawPush Ns (regTrk K D r) n
    | some _ =>
        (peekTrack Ns (regTrk K D r)).bind fun top ↦
          if top = some n then
            rawPush Ns (errTrk K D) ⟨0, hB⟩
          else
            SubTM.noop Ns (nTrkOf K D) B

private theorem compilePush_bounded {Ns K D B : ℕ} (hB : 0 < B) {n : ℕ} (hn : n < B)
    (r : Fin K) (ω : State (Fin K)) (hval : StateBoundedVal B ω)
    (scratch : Fin (2 * D) → List (Fin B)) (L : ℕ) :
    BoundedTrackRun (compilePush (Ns := Ns) hB ⟨n, hn⟩ r) 5
      (encodeStateTracks hB ω scratch) L ()
      (encodeStateTracks hB (eval (.push n r) ω) scratch) := by
  unfold compilePush
  rcases ω with ⟨φ, _ | c⟩
  · have herr : (encodeStateTracks hB (φ, 0) scratch (errTrk K D)) = [] := by
      simp [encodeStateTracks_err]
    have hupd0 : Function.update (encodeStateTracks hB (φ, 0) scratch) (errTrk K D) [] =
        encodeStateTracks hB (φ, 0) scratch :=
      update_encodeStateTracks_err hB φ 0 0 scratch
    have hpop : BoundedTrackRun (rawPop Ns (errTrk K D)) 1
        (encodeStateTracks hB (φ, 0) scratch) L none
        (encodeStateTracks hB (φ, 0) scratch) := by
      simpa [herr, hupd0] using rawPop_bounded Ns (errTrk K D)
        (encodeStateTracks hB (φ, 0) scratch) L
    have hpush : ∀ L₂, BoundedTrackRun (rawPush Ns (regTrk K D r) ⟨n, hn⟩) 1
        (encodeStateTracks hB (φ, 0) scratch) L₂ ()
        (encodeStateTracks hB (eval (.push n r) (φ, 0)) scratch) := fun L₂ ↦ by
      have hp := rawPush_bounded Ns (regTrk K D r) ⟨n, hn⟩
        (encodeStateTracks hB (φ, 0) scratch) L₂
      rw [encodeStateTracks_reg, ← stackToFin_cons_of_lt hB hn (φ r),
        update_encodeStateTracks_reg] at hp
      rw [eval_push, pushOp_zero]
      exact hp
    exact BoundedTrackRun.bind_le hpop hpush
  · have herr : encodeStateTracks hB (φ, c + 1) scratch (errTrk K D) =
        ⟨0, hB⟩ :: List.replicate c ⟨0, hB⟩ := by
      simp [encodeStateTracks_err, List.replicate_succ]
    have hpop : BoundedTrackRun (rawPop Ns (errTrk K D)) 1
        (encodeStateTracks hB (φ, c + 1) scratch) L (some ⟨0, hB⟩)
        (encodeStateTracks hB (φ, c) scratch) := by
      have hp := rawPop_bounded Ns (errTrk K D) (encodeStateTracks hB (φ, c + 1) scratch) L
      rw [herr, List.head?_cons, List.tail_cons, update_encodeStateTracks_err] at hp
      exact hp
    have hpeek : ∀ L₂, BoundedTrackRun (peekTrack Ns (regTrk K D r)) 3
        (encodeStateTracks hB (φ, c) scratch) L₂
        ((stackToFin hB (φ r)).head?) (encodeStateTracks hB (φ, c) scratch) := fun L₂ ↦ by
      have hp := peekTrack_bounded Ns (regTrk K D r) (encodeStateTracks hB (φ, c) scratch) L₂
      rw [encodeStateTracks_reg] at hp
      exact hp
    have hiff := head?_stackToFin hB (hval r) n hn
    by_cases htop : (stackToFin hB (φ r)).head? = some ⟨n, hn⟩
    · have htop' : (φ r).head? = some n := hiff.mp htop
      have hrest : ∀ L₃, BoundedTrackRun (rawPush Ns (errTrk K D) ⟨0, hB⟩) 1
          (encodeStateTracks hB (φ, c) scratch) L₃ ()
          (encodeStateTracks hB (eval (.push n r) (φ, c + 1)) scratch) := fun L₃ ↦ by
        have hp := rawPush_bounded Ns (errTrk K D) ⟨0, hB⟩
          (encodeStateTracks hB (φ, c) scratch) L₃
        rw [encodeStateTracks_err, ← List.replicate_succ,
          update_encodeStateTracks_err] at hp
        have hev : eval (.push n r) (φ, c + 1) = (φ, c + 1) := by
          rw [eval_push, pushOp_succ]
          simp [htop']
        rw [hev]
        exact hp
      exact BoundedTrackRun.bind_le (P₂ := 4) hpop fun L₂ ↦
        BoundedTrackRun.bind_le (P₂ := 1) (P := 4) (hpeek L₂) fun L₃ ↦ by
          simp only [htop, ↓reduceIte]
          exact hrest L₃
    · have htop' : (φ r).head? ≠ some n := mt hiff.mpr htop
      have hrest : ∀ L₃, BoundedTrackRun (SubTM.noop Ns (nTrkOf K D) B) 1
          (encodeStateTracks hB (φ, c) scratch) L₃ ()
          (encodeStateTracks hB (eval (.push n r) (φ, c + 1)) scratch) := fun L₃ ↦ by
        have hev : eval (.push n r) (φ, c + 1) = (φ, c) := by
          rw [eval_push, pushOp_succ]
          simp [htop']
        rw [hev]
        exact noop_bounded Ns (encodeStateTracks hB (φ, c) scratch) L₃
      exact BoundedTrackRun.bind_le (P₂ := 4) hpop fun L₂ ↦
        BoundedTrackRun.bind_le (P₂ := 1) (P := 4) (hpeek L₂) fun L₃ ↦ by
          simp only [htop, ↓reduceIte]
          exact hrest L₃

/-- Simulate `POP[n] r` (`n < B`) in `P = 6` primitive units. -/
@[expose]
def compilePop {Ns K D B : ℕ} (hB : 0 < B) (n : Fin B) (r : Fin K) :
    SubTM Ns (nTrkOf K D) B Unit :=
  (rawPop Ns (errTrk K D)).bind fun eo ↦
    match eo with
    | none =>
        (rawPop Ns (regTrk K D r)).bind fun vo ↦
          match vo with
          | none => rawPush Ns (errTrk K D) ⟨0, hB⟩
          | some m =>
              if m = n then
                SubTM.noop Ns (nTrkOf K D) B
              else
                (rawPush Ns (regTrk K D r) m).bind fun _ ↦
                  rawPush Ns (errTrk K D) ⟨0, hB⟩
    | some _ =>
        (rawPush Ns (errTrk K D) ⟨0, hB⟩).bind fun _ ↦
          (peekTrack Ns (regTrk K D r)).bind fun top ↦
            if top = some n then
              SubTM.noop Ns (nTrkOf K D) B
            else
              rawPush Ns (errTrk K D) ⟨0, hB⟩

private theorem compilePop_bounded {Ns K D B : ℕ} (hB : 0 < B) {n : ℕ} (hn : n < B)
    (r : Fin K) (ω : State (Fin K)) (hval : StateBoundedVal B ω)
    (scratch : Fin (2 * D) → List (Fin B)) (L : ℕ) :
    BoundedTrackRun (compilePop (Ns := Ns) hB ⟨n, hn⟩ r) 6
      (encodeStateTracks hB ω scratch) L ()
      (encodeStateTracks hB (eval (.pop n r) ω) scratch) := by
  unfold compilePop
  rcases ω with ⟨φ, _ | c⟩
  · have herr : encodeStateTracks hB (φ, 0) scratch (errTrk K D) = [] := by
      simp [encodeStateTracks_err]
    have hupd0 : Function.update (encodeStateTracks hB (φ, 0) scratch) (errTrk K D) [] =
        encodeStateTracks hB (φ, 0) scratch :=
      update_encodeStateTracks_err hB φ 0 0 scratch
    have hpopE : BoundedTrackRun (rawPop Ns (errTrk K D)) 1
        (encodeStateTracks hB (φ, 0) scratch) L none
        (encodeStateTracks hB (φ, 0) scratch) := by
      have hp := rawPop_bounded Ns (errTrk K D) (encodeStateTracks hB (φ, 0) scratch) L
      rw [herr, List.head?_nil, List.tail_nil, hupd0] at hp
      exact hp
    rcases hs : φ r with _ | ⟨m, tl⟩
    · have hreg : encodeStateTracks hB (φ, 0) scratch (regTrk K D r) = [] := by
        simp [encodeStateTracks_reg, hs]
      have hupdR : Function.update (encodeStateTracks hB (φ, 0) scratch) (regTrk K D r) [] =
          encodeStateTracks hB (φ, 0) scratch := by
        have hu := update_encodeStateTracks_reg hB φ 0 scratch r []
        have hφ : Function.update φ r [] = φ := by
          funext z; by_cases hz : z = r <;> simp [hz, hs]
        rw [stackToFin_nil, hφ] at hu
        exact hu
      have hpopR : ∀ L₂, BoundedTrackRun (rawPop Ns (regTrk K D r)) 1
          (encodeStateTracks hB (φ, 0) scratch) L₂ none
          (encodeStateTracks hB (φ, 0) scratch) := fun L₂ ↦ by
        have hp := rawPop_bounded Ns (regTrk K D r) (encodeStateTracks hB (φ, 0) scratch) L₂
        rw [hreg, List.head?_nil, List.tail_nil, hupdR] at hp
        exact hp
      have hpushE : ∀ L₃, BoundedTrackRun (rawPush Ns (errTrk K D) ⟨0, hB⟩) 1
          (encodeStateTracks hB (φ, 0) scratch) L₃ ()
          (encodeStateTracks hB (eval (.pop n r) (φ, 0)) scratch) := fun L₃ ↦ by
        have hp := rawPush_bounded Ns (errTrk K D) ⟨0, hB⟩
          (encodeStateTracks hB (φ, 0) scratch) L₃
        rw [encodeStateTracks_err] at hp
        dsimp only [List.replicate] at hp
        rw [show ([⟨0, hB⟩] : List (Fin B)) = List.replicate 1 ⟨0, hB⟩ from rfl,
          update_encodeStateTracks_err] at hp
        have hev : eval (.pop n r) (φ, 0) = (φ, 1) := by
          rw [eval_pop, hs, popOp_nil_zero]
          have hφ : Function.update φ r [] = φ := by
            funext z; by_cases hz : z = r <;> simp [hz, hs]
          rw [hφ]
        rw [hev]
        exact hp
      exact BoundedTrackRun.bind_le (P₂ := 2) hpopE fun L₂ ↦
        BoundedTrackRun.bind_le (P := 2) (hpopR L₂) hpushE
    · have hm : m < B := by
        have hmem : m ∈ (φ, 0).1 r := by dsimp only; rw [hs]; exact .head _
        exact hval r m hmem
      have hreg : encodeStateTracks hB (φ, 0) scratch (regTrk K D r) =
          ⟨m, hm⟩ :: stackToFin hB tl := by
        simp [encodeStateTracks_reg, hs, hm]
      have hpopR : ∀ L₂, BoundedTrackRun (rawPop Ns (regTrk K D r)) 1
          (encodeStateTracks hB (φ, 0) scratch) L₂ (some ⟨m, hm⟩)
          (encodeStateTracks hB (Function.update φ r tl, 0) scratch) := fun L₂ ↦ by
        have hp := rawPop_bounded Ns (regTrk K D r) (encodeStateTracks hB (φ, 0) scratch) L₂
        rw [hreg, List.head?_cons, List.tail_cons, update_encodeStateTracks_reg] at hp
        exact hp
      by_cases hmn : m = n
      · subst hmn
        have hfinEq : (⟨m, hm⟩ : Fin B) = ⟨m, hn⟩ := rfl
        have hnoop : ∀ L₃, BoundedTrackRun (SubTM.noop Ns (nTrkOf K D) B) 1
            (encodeStateTracks hB (Function.update φ r tl, 0) scratch) L₃ ()
            (encodeStateTracks hB (eval (.pop m r) (φ, 0)) scratch) := fun L₃ ↦ by
          have hev : eval (.pop m r) (φ, 0) = (Function.update φ r tl, 0) := by
            rw [eval_pop, hs, popOp_cons_self_zero]
          rw [hev]
          exact noop_bounded Ns (encodeStateTracks hB (Function.update φ r tl, 0) scratch) L₃
        exact BoundedTrackRun.bind_le (P₂ := 2) hpopE fun L₂ ↦
          BoundedTrackRun.bind_le (P₂ := 1) (P := 2) (hpopR L₂) fun L₃ ↦ by
            simp only [hfinEq, ↓reduceIte]
            exact hnoop L₃
      · have hfinNe : (⟨m, hm⟩ : Fin B) ≠ ⟨n, hn⟩ := fun h ↦ hmn (congrArg Fin.val h)
        have hrestoreR : ∀ L₃, BoundedTrackRun (rawPush Ns (regTrk K D r) ⟨m, hm⟩) 1
            (encodeStateTracks hB (Function.update φ r tl, 0) scratch) L₃ ()
            (encodeStateTracks hB (φ, 0) scratch) := fun L₃ ↦ by
          have hp := rawPush_bounded Ns (regTrk K D r) ⟨m, hm⟩
            (encodeStateTracks hB (Function.update φ r tl, 0) scratch) L₃
          rw [encodeStateTracks_reg] at hp
          dsimp only at hp
          rw [Function.update_self, ← stackToFin_cons_of_lt hB hm tl,
            update_encodeStateTracks_reg] at hp
          have hφ : Function.update (Function.update φ r tl) r (m :: tl) = φ := by
            funext z; by_cases hz : z = r <;> simp [hz, hs]
          rw [hφ] at hp
          exact hp
        have hpushE : ∀ L₄, BoundedTrackRun (rawPush Ns (errTrk K D) ⟨0, hB⟩) 1
            (encodeStateTracks hB (φ, 0) scratch) L₄ ()
            (encodeStateTracks hB (eval (.pop n r) (φ, 0)) scratch) := fun L₄ ↦ by
          have hp := rawPush_bounded Ns (errTrk K D) ⟨0, hB⟩
            (encodeStateTracks hB (φ, 0) scratch) L₄
          rw [encodeStateTracks_err] at hp
          dsimp only [List.replicate] at hp
          rw [show ([⟨0, hB⟩] : List (Fin B)) = List.replicate 1 ⟨0, hB⟩ from rfl,
            update_encodeStateTracks_err] at hp
          have hev : eval (.pop n r) (φ, 0) = (φ, 1) := by
            rw [eval_pop, hs, popOp_cons_ne_zero hmn]
            have hφ : Function.update φ r (m :: tl) = φ := by
              funext z; by_cases hz : z = r <;> simp [hz, hs]
            rw [hφ]
          rw [hev]
          exact hp
        exact BoundedTrackRun.bind_le (P₂ := 3) hpopE fun L₂ ↦
          BoundedTrackRun.bind_le (P₂ := 2) (P := 3) (hpopR L₂) fun L₃ ↦ by
            simp only [hfinNe, ↓reduceIte]
            exact BoundedTrackRun.bind_le (P := 2) (hrestoreR L₃) hpushE
  · have herr : encodeStateTracks hB (φ, c + 1) scratch (errTrk K D) =
        ⟨0, hB⟩ :: List.replicate c ⟨0, hB⟩ := by
      simp [encodeStateTracks_err, List.replicate_succ]
    have hpopE : BoundedTrackRun (rawPop Ns (errTrk K D)) 1
        (encodeStateTracks hB (φ, c + 1) scratch) L (some ⟨0, hB⟩)
        (encodeStateTracks hB (φ, c) scratch) := by
      have hp := rawPop_bounded Ns (errTrk K D) (encodeStateTracks hB (φ, c + 1) scratch) L
      rw [herr, List.head?_cons, List.tail_cons, update_encodeStateTracks_err] at hp
      exact hp
    have hpushE1 : ∀ L₂, BoundedTrackRun (rawPush Ns (errTrk K D) ⟨0, hB⟩) 1
        (encodeStateTracks hB (φ, c) scratch) L₂ ()
        (encodeStateTracks hB (φ, c + 1) scratch) := fun L₂ ↦ by
      have hp := rawPush_bounded Ns (errTrk K D) ⟨0, hB⟩
        (encodeStateTracks hB (φ, c) scratch) L₂
      rw [encodeStateTracks_err, ← List.replicate_succ, update_encodeStateTracks_err] at hp
      exact hp
    have hpeek : ∀ L₃, BoundedTrackRun (peekTrack Ns (regTrk K D r)) 3
        (encodeStateTracks hB (φ, c + 1) scratch) L₃
        ((stackToFin hB (φ r)).head?) (encodeStateTracks hB (φ, c + 1) scratch) := fun L₃ ↦ by
      have hp := peekTrack_bounded Ns (regTrk K D r)
        (encodeStateTracks hB (φ, c + 1) scratch) L₃
      rw [encodeStateTracks_reg] at hp
      exact hp
    have hiff := head?_stackToFin hB (hval r) n hn
    by_cases htop : (stackToFin hB (φ r)).head? = some ⟨n, hn⟩
    · have htop' : (φ r).head? = some n := hiff.mp htop
      have hend : ∀ L₄, BoundedTrackRun (SubTM.noop Ns (nTrkOf K D) B) 1
          (encodeStateTracks hB (φ, c + 1) scratch) L₄ ()
          (encodeStateTracks hB (eval (.pop n r) (φ, c + 1)) scratch) := fun L₄ ↦ by
        have hev : eval (.pop n r) (φ, c + 1) = (φ, c + 1) := by
          rw [eval_pop, popOp_succ]
          simp [htop']
        rw [hev]
        exact noop_bounded Ns (encodeStateTracks hB (φ, c + 1) scratch) L₄
      exact BoundedTrackRun.bind_le (P₂ := 5) hpopE fun L₂ ↦
        BoundedTrackRun.bind_le (P₂ := 4) (P := 5) (hpushE1 L₂) fun L₃ ↦
          BoundedTrackRun.bind_le (P₂ := 1) (P := 4) (hpeek L₃) fun L₄ ↦ by
            simp only [htop, ↓reduceIte]
            exact hend L₄
    · have htop' : (φ r).head? ≠ some n := mt hiff.mpr htop
      have hend : ∀ L₄, BoundedTrackRun (rawPush Ns (errTrk K D) ⟨0, hB⟩) 1
          (encodeStateTracks hB (φ, c + 1) scratch) L₄ ()
          (encodeStateTracks hB (eval (.pop n r) (φ, c + 1)) scratch) := fun L₄ ↦ by
        have hp := rawPush_bounded Ns (errTrk K D) ⟨0, hB⟩
          (encodeStateTracks hB (φ, c + 1) scratch) L₄
        rw [encodeStateTracks_err, ← List.replicate_succ, update_encodeStateTracks_err] at hp
        have hev : eval (.pop n r) (φ, c + 1) = (φ, c + 2) := by
          rw [eval_pop, popOp_succ]
          simp [htop']
        rw [hev]
        exact hp
      exact BoundedTrackRun.bind_le (P₂ := 5) hpopE fun L₂ ↦
        BoundedTrackRun.bind_le (P₂ := 4) (P := 5) (hpushE1 L₂) fun L₃ ↦
          BoundedTrackRun.bind_le (P₂ := 1) (P := 4) (hpeek L₃) fun L₄ ↦ by
            simp only [htop, ↓reduceIte]
            exact hend L₄

mutual
  /-- Polynomial bound on the primitive budget `P` of `compileTerm` on a safe term `s` in terms of
  an upper bound `M` on the stack lengths of its enclosing normal registers. -/
  @[expose]
  noncomputable def safePrimPoly {K : ℕ} : RawTerm (Fin K) → Polynomial ℕ
    | .skip => 1
    | .push _ _ => 6
    | .pop _ _ => 6
    | .seq s₁ s₂ => safePrimPoly s₁ + safePrimPoly s₂
    | .ifEq _ _ b => 4 + safePrimPoly b
    | .normal _ b => safePrimPoly b
    | .forLoop _ bs => 7 * X + 6 + X * (2 + bodyPrimPoly bs)
    | .rofLoop _ bs => 7 * X + 6 + X * (2 + bodyPrimPoly bs)

  /-- Pointwise polynomial upper bound on primitive budgets across `bs`. -/
  @[expose]
  noncomputable def bodyPrimPoly {K : ℕ} : BodyList (Fin K) → Polynomial ℕ
    | .single b => safePrimPoly b
    | .cons b rest => safePrimPoly b + bodyPrimPoly rest
end

mutual
  /-- Compile any `RawTerm (Fin K)` with `maxConst t ≤ B` and `d + loopDepth t ≤ D` into a `SubTM`.
  -/
  @[expose]
  def compileTerm {Ns K D B : ℕ} (hB : 0 < B) (d : ℕ) :
      (t : RawTerm (Fin K)) → maxConst t ≤ B → d + loopDepth t ≤ D →
        SubTM Ns (nTrkOf K D) B Unit
    | .skip, _, _ => SubTM.noop Ns (nTrkOf K D) B
    | .push n r, hC, _ => compilePush hB ⟨n, Nat.lt_of_succ_le hC⟩ r
    | .pop n r, hC, _ => compilePop hB ⟨n, Nat.lt_of_succ_le hC⟩ r
    | .seq t₁ t₂, hC, hD =>
        (compileTerm hB d t₁ ((le_max_left _ _).trans hC)
          ((Nat.add_le_add_left (loopDepth_seq_left t₁ t₂) d).trans hD)).bind fun _ ↦
          compileTerm hB d t₂ ((le_max_right _ _).trans hC)
            ((Nat.add_le_add_left (loopDepth_seq_right t₁ t₂) d).trans hD)
    | .ifEq r n b, hC, hD =>
        let nFin : Fin B := ⟨n, Nat.lt_of_succ_le ((le_max_left _ _).trans hC)⟩
        (peekTrack Ns (regTrk K D r)).bind fun top ↦
          if top = some nFin then
            compileTerm hB d b ((le_max_right _ _).trans hC) hD
          else
            SubTM.noop Ns (nTrkOf K D) B
    | .normal _ b, hC, hD => compileTerm hB d b hC hD
    | .forLoop r bs, hC, hD =>
        have hd : d < D := by change d + (loopDepthBody bs + 1) ≤ D at hD; omega
        (copyTrack Ns (regTrk K D r) (drvTrk K D d hd) (tmpTrk K D d hd)).bind fun _ ↦
          SubTM.whileLoop
            ((rawPop Ns (drvTrk K D d hd)).bind fun vo ↦
              match vo with
              | none => returnVal Ns (nTrkOf K D) B false
              | some v =>
                  (compileBody hB (d + 1) bs v.val hC
                    (by change d + (loopDepthBody bs + 1) ≤ D at hD; omega)).bind fun _ ↦
                    returnVal Ns (nTrkOf K D) B true)
    | .rofLoop r bs, hC, hD =>
        have hd : d < D := by change d + (loopDepthBody bs + 1) ≤ D at hD; omega
        (copyRevTrack Ns (regTrk K D r) (drvTrk K D d hd) (tmpTrk K D d hd)).bind fun _ ↦
          SubTM.whileLoop
            ((rawPop Ns (drvTrk K D d hd)).bind fun vo ↦
              match vo with
              | none => returnVal Ns (nTrkOf K D) B false
              | some v =>
                  (compileBody hB (d + 1) bs v.val hC
                    (by change d + (loopDepthBody bs + 1) ≤ D at hD; omega)).bind fun _ ↦
                    returnVal Ns (nTrkOf K D) B true)

  /-- Compile body `bs.select idx` of a `BodyList`. -/
  @[expose]
  def compileBody {Ns K D B : ℕ} (hB : 0 < B) (d : ℕ) :
      (bs : BodyList (Fin K)) → (idx : ℕ) → maxConstBody bs ≤ B → d + loopDepthBody bs ≤ D →
        SubTM Ns (nTrkOf K D) B Unit
    | .single b, _, hC, hD => compileTerm hB d b hC hD
    | .cons b rest, 0, hC, hD =>
        compileTerm hB d b ((le_max_left _ _).trans hC)
          ((Nat.add_le_add_left (loopDepthBody_cons_left b rest) d).trans hD)
    | .cons b rest, j + 1, hC, hD =>
        compileBody hB d rest j ((le_max_right _ _).trans hC)
          ((Nat.add_le_add_left (loopDepthBody_cons_right b rest) d).trans hD)
end

private theorem compileLoop_while_bounded {Ns K D B : ℕ} (hB : 0 < B)
    (d : ℕ) (hd : d < D) (bs : BodyList (Fin K)) (hC : maxConstBody bs ≤ B)
    (hD : d + 1 + loopDepthBody bs ≤ D)
    (vars : List (Fin K)) (hro : ∀ y ∈ vars, ¬ bs.writes y) (M : ℕ)
    (hsel : ∀ (idx : ℕ) (ω : State (Fin K)),
      StateBoundedVal B ω → (∀ y ∈ vars, (ω.1 y).length ≤ M) →
      ∀ (scratch : Fin (2 * D) → List (Fin B)),
        (∀ k : Fin (2 * D), 2 * (d + 1) ≤ k.val → scratch k = []) →
        ∀ L : ℕ,
          BoundedTrackRun (compileBody (Ns := Ns) hB (d + 1) bs idx hC hD)
            ((bodyPrimPoly bs).eval M)
            (encodeStateTracks hB ω scratch) L ()
            (encodeStateTracks hB (eval (bs.select idx) ω) scratch))
    (drv : Stack) (hdrvB : ∀ v ∈ drv, v < B)
    (ω : State (Fin K)) (hval : StateBoundedVal B ω) (hM : ∀ y ∈ vars, (ω.1 y).length ≤ M)
    (scratch : Fin (2 * D) → List (Fin B))
    (hscr : ∀ k : Fin (2 * D), 2 * d ≤ k.val → scratch k = []) (L : ℕ) :
    let loopBody : SubTM Ns (nTrkOf K D) B Bool :=
      (rawPop Ns (drvTrk K D d hd)).bind fun vo ↦
        match vo with
        | none => returnVal Ns (nTrkOf K D) B false
        | some v => (compileBody hB (d + 1) bs v.val hC hD).bind fun _ ↦
            returnVal Ns (nTrkOf K D) B true
    BoundedTrackRun (SubTM.whileLoop loopBody)
      (drv.length * (2 + (bodyPrimPoly bs).eval M) + 2)
      (Function.update (encodeStateTracks hB ω scratch) (drvTrk K D d hd) (stackToFin hB drv))
      L ()
      (encodeStateTracks hB (evalLoop bs drv ω) scratch) := by
  intro loopBody
  let drvIdx : Fin (2 * D) := ⟨2 * d, by omega⟩
  have hscrUpdate : ∀ (s : List (Fin B)) (ω' : State (Fin K)),
      Function.update (encodeStateTracks hB ω' scratch) (drvTrk K D d hd) s =
        encodeStateTracks hB ω' (Function.update scratch drvIdx s) := by
    intro s ω'
    funext t
    by_cases ht : t = drvTrk K D d hd
    · subst ht; simp [encodeStateTracks_drv, drvIdx]
    · simp only [Function.update_of_ne ht, encodeStateTracks]
      split_ifs with htK htEq
      · rfl
      · rfl
      · have hne : (⟨t.val - (K + 1), by have : t.val < K + 1 + 2 * D := t.isLt; omega⟩ :
            Fin (2 * D)) ≠ drvIdx := by
          intro h
          apply ht
          apply Fin.ext
          have hv := congrArg Fin.val h
          dsimp only [drvTrk, drvIdx] at hv ⊢
          omega
        exact (Function.update_of_ne hne s scratch).symm
  have hscrEmptyEq : Function.update scratch drvIdx [] = scratch := by
    funext k
    by_cases hk : k = drvIdx
    · subst hk; simp [hscr drvIdx le_rfl]
    · simp [Function.update_of_ne hk]
  induction drv generalizing ω L with
  | nil =>
    intro hwf
    rw [stackToFin_nil, hscrUpdate [] ω, hscrEmptyEq] at hwf ⊢
    rw [evalLoop_nil]
    have hdr0 : encodeStateTracks hB ω scratch (drvTrk K D d hd) = [] := by
      rw [encodeStateTracks_drv]; exact hscr drvIdx le_rfl
    have hEq : Function.update (encodeStateTracks hB ω scratch) (drvTrk K D d hd) [] =
        encodeStateTracks hB ω scratch := by
      rw [hscrUpdate, hscrEmptyEq]
    have hpop : BoundedTrackRun (rawPop Ns (drvTrk K D d hd)) 1
        (encodeStateTracks hB ω scratch) L none (encodeStateTracks hB ω scratch) := by
      have hp := rawPop_bounded Ns (drvTrk K D d hd) (encodeStateTracks hB ω scratch) L
      rw [hdr0, List.head?_nil, List.tail_nil, hEq] at hp
      exact hp
    have hbody : BoundedTrackRun loopBody 2 (encodeStateTracks hB ω scratch) L false
        (encodeStateTracks hB ω scratch) :=
      BoundedTrackRun.bind_le hpop
        (fun L₂ ↦ returnVal_bounded Ns false (encodeStateTracks hB ω scratch) L₂)
    rcases hbody hwf with ⟨L₂, st, hwf₂, hL₂, hst, hy⟩
    simp only [List.length_nil, Nat.zero_mul, Nat.zero_add]
    exact ⟨L₂, st, hwf₂, hL₂, hst, SubTM.whileLoop_exit hy⟩
  | cons i tl ih =>
    intro hwf
    have hi : i < B := hdrvB i (.head _)
    have htlB : ∀ v ∈ tl, v < B := fun v hv ↦ hdrvB v (.tail _ hv)
    let scr1 := Function.update scratch drvIdx (stackToFin hB tl)
    have hscr1Above : ∀ k : Fin (2 * D), 2 * (d + 1) ≤ k.val → scr1 k = [] := by
      intro k hk
      have hne : k ≠ drvIdx := by
        intro h; have := congrArg Fin.val h; dsimp only [drvIdx] at this; omega
      simp [scr1, Function.update_of_ne hne, hscr k (by omega)]
    rw [stackToFin_cons_of_lt hB hi tl] at hwf ⊢
    let S₀ := Function.update (encodeStateTracks hB ω scratch) (drvTrk K D d hd)
      (⟨i, hi⟩ :: stackToFin hB tl)
    have hpop : BoundedTrackRun (rawPop Ns (drvTrk K D d hd)) 1 S₀ L (some ⟨i, hi⟩)
        (encodeStateTracks hB ω scr1) := by
      have hp := rawPop_bounded Ns (drvTrk K D d hd) S₀ L
      have hS₀d : S₀ (drvTrk K D d hd) = ⟨i, hi⟩ :: stackToFin hB tl := by simp [S₀]
      have hS₀t : Function.update S₀ (drvTrk K D d hd) (stackToFin hB tl) =
          encodeStateTracks hB ω scr1 := by
        dsimp only [S₀]; rw [Function.update_idem, hscrUpdate]
      rw [hS₀d, List.head?_cons, List.tail_cons, hS₀t] at hp
      exact hp
    have hstepBody : BoundedTrackRun loopBody (2 + (bodyPrimPoly bs).eval M) S₀ L true
        (encodeStateTracks hB (eval (bs.select i) ω) scr1) :=
      BoundedTrackRun.bind_le (P₂ := 1 + (bodyPrimPoly bs).eval M) hpop fun L₂ ↦
        BoundedTrackRun.bind_le (P := 1 + (bodyPrimPoly bs).eval M)
          (hsel i ω hval hM scr1 hscr1Above L₂) fun L₃ ↦
            returnVal_bounded Ns true (encodeStateTracks hB (eval (bs.select i) ω) scr1) L₃
    rcases hstepBody hwf with ⟨Lm, st₁, hwfm, hLm, hst₁, hy₁⟩
    rw [← hscrUpdate (stackToFin hB tl) (eval (bs.select i) ω)] at hwfm hy₁
    have hval' : StateBoundedVal B (eval (bs.select i) ω) :=
      eval_preserves_boundedVal (bs.select i) ((maxConst_select_le bs i).trans hC) ω hval
    have hM' : ∀ y ∈ vars, ((eval (bs.select i) ω).1 y).length ≤ M := by
      intro y hy
      rw [eval_readOnly (bs.select i) (bs.not_writes_select (hro y hy) i)]
      exact hM y hy
    rcases ih htlB (eval (bs.select i) ω) hval' hM' Lm hwfm with
      ⟨L₂, st₂, hwf₂, hL₂, hst₂, hy₂⟩
    rw [evalLoop_cons]
    let Pstep := 2 + (bodyPrimPoly bs).eval M
    let Prest := tl.length * Pstep + 2
    have hPeq : (i :: tl).length * Pstep + 2 = Pstep + Prest := by
      dsimp only [Prest, List.length_cons]
      rw [Nat.succ_mul]
      omega
    rw [hPeq]
    refine ⟨L₂, st₁ + st₂, hwf₂, by dsimp only [Pstep, Prest]; omega, ?_,
      (SubTM.whileLoop_continue hy₁).trans hy₂⟩
    have hb₁ : st₁ ≤ Pstep * (2 * (L + (Pstep + Prest)) + 1) :=
      hst₁.trans (Nat.mul_le_mul_left Pstep (by dsimp only [Pstep, Prest]; omega))
    have hb₂ : st₂ ≤ Prest * (2 * (L + (Pstep + Prest)) + 1) :=
      hst₂.trans (Nat.mul_le_mul_left Prest (by dsimp only [Pstep, Prest]; omega))
    calc st₁ + st₂
        ≤ Pstep * (2 * (L + (Pstep + Prest)) + 1) + Prest * (2 * (L + (Pstep + Prest)) + 1) :=
          Nat.add_le_add hb₁ hb₂
      _ = (Pstep + Prest) * (2 * (L + (Pstep + Prest)) + 1) := (Nat.add_mul _ _ _).symm

mutual
  /-- Correctness and polynomial primitive-budget bound of `compileTerm` on safe terms inside
  `NORMAL vars {s}`. -/
  theorem compileTerm_safe_bounded {Ns K D B : ℕ} (hB : 0 < B) (vars : List (Fin K)) (M : ℕ)
      (d : ℕ) :
      (s : RawTerm (Fin K)) → (hC : maxConst s ≤ B) → (hD : d + loopDepth s ≤ D) →
        s.LeadsOnlyIn vars → (∀ y ∈ vars, ¬ s.writes y) →
        ∀ (ω : State (Fin K)), StateBoundedVal B ω → (∀ y ∈ vars, (ω.1 y).length ≤ M) →
        ∀ (scratch : Fin (2 * D) → List (Fin B)),
          (∀ k : Fin (2 * D), 2 * d ≤ k.val → scratch k = []) →
          ∀ L : ℕ,
            BoundedTrackRun (compileTerm (Ns := Ns) hB d s hC hD) ((safePrimPoly s).eval M)
              (encodeStateTracks hB ω scratch) L ()
              (encodeStateTracks hB (eval s ω) scratch)
    | .skip, hC, hD, _, _, ω, _, _, scratch, _, L => by
        rw [eval_skip]
        simpa [compileTerm, safePrimPoly] using noop_bounded Ns
          (encodeStateTracks hB ω scratch) L
    | .push n r, hC, hD, _, _, ω, hval, _, scratch, _, L =>
        (compilePush_bounded hB (Nat.lt_of_succ_le hC) r ω hval scratch L).mono
          (by simp [safePrimPoly])
    | .pop n r, hC, hD, _, _, ω, hval, _, scratch, _, L => by
        simpa [compileTerm, safePrimPoly] using
          compilePop_bounded hB (Nat.lt_of_succ_le hC) r ω hval scratch L
    | .seq s₁ s₂, hC, hD, hlead, hro, ω, hval, hM, scratch, hscr, L => by
        rw [eval_seq]
        simp only [compileTerm, safePrimPoly, eval_add]
        have hro1 : ∀ y ∈ vars, ¬ s₁.writes y := fun y hy hw ↦ hro y hy (.inl hw)
        have hro2 : ∀ y ∈ vars, ¬ s₂.writes y := fun y hy hw ↦ hro y hy (.inr hw)
        have h1 := compileTerm_safe_bounded (Ns := Ns) hB vars M d s₁
          ((le_max_left _ _).trans hC)
          ((Nat.add_le_add_left (loopDepth_seq_left s₁ s₂) d).trans hD)
          hlead.1 hro1 ω hval hM scratch hscr L
        have hval1 : StateBoundedVal B (eval s₁ ω) :=
          eval_preserves_boundedVal s₁ ((le_max_left _ _).trans hC) ω hval
        have hM1 : ∀ y ∈ vars, ((eval s₁ ω).1 y).length ≤ M := by
          intro y hy
          rw [eval_readOnly s₁ (hro1 y hy)]
          exact hM y hy
        exact BoundedTrackRun.bind_le h1 fun L₂ ↦ compileTerm_safe_bounded hB vars M d s₂
          ((le_max_right _ _).trans hC)
          ((Nat.add_le_add_left (loopDepth_seq_right s₁ s₂) d).trans hD)
          hlead.2 hro2 (eval s₁ ω) hval1 hM1 scratch hscr L₂
    | .ifEq r n b, hC, hD, hlead, hro, (φ, c), hval, hM, scratch, hscr, L => by
        have hn : n < B := Nat.lt_of_succ_le ((le_max_left _ _).trans hC)
        have hpeek : BoundedTrackRun (peekTrack Ns (regTrk K D r)) 3
            (encodeStateTracks hB (φ, c) scratch) L
            ((stackToFin hB (φ r)).head?) (encodeStateTracks hB (φ, c) scratch) := by
          have hp := peekTrack_bounded Ns (regTrk K D r)
            (encodeStateTracks hB (φ, c) scratch) L
          rw [encodeStateTracks_reg] at hp
          exact hp
        have hiff := head?_stackToFin hB (hval r) n hn
        simp only [compileTerm, safePrimPoly, eval_add, eval_ofNat]
        by_cases htop : (stackToFin hB (φ r)).head? = some ⟨n, hn⟩
        · have htop' : (φ r).head? = some n := hiff.mp htop
          have hev : eval (.ifEq r n b) (φ, c) = eval b (φ, c) := by
            rw [eval_ifEq]; simp [htop']
          rw [hev]
          exact BoundedTrackRun.bind_le (P₂ := (safePrimPoly b).eval M) hpeek fun L₂ ↦ by
            simp only [htop, ↓reduceIte]
            exact compileTerm_safe_bounded hB vars M d b
              ((le_max_right _ _).trans hC) hD hlead hro (φ, c) hval hM scratch hscr L₂
        · have htop' : (φ r).head? ≠ some n := mt hiff.mpr htop
          have hev : eval (.ifEq r n b) (φ, c) = (φ, c) := by
            rw [eval_ifEq]; simp [htop']
          rw [hev]
          exact BoundedTrackRun.bind_le (P₂ := 1) hpeek fun L₂ ↦ by
            simp only [htop, ↓reduceIte]
            exact noop_bounded Ns (encodeStateTracks hB (φ, c) scratch) L₂
    | .normal _ b, hC, hD, hlead, hro, ω, hval, hM, scratch, hscr, L => by
        rw [eval_normal]
        exact compileTerm_safe_bounded hB vars M d b hC hD hlead hro ω hval hM scratch hscr L
    | .forLoop r bs, hC, hD, hlead, hro, ω, hval, hM, scratch, hscr, L => by
        rw [eval_forLoop]
        dsimp only [compileTerm]
        have hd : d < D := by change d + (loopDepthBody bs + 1) ≤ D at hD; omega
        have hD' : d + 1 + loopDepthBody bs ≤ D := by
          change d + (loopDepthBody bs + 1) ≤ D at hD; omega
        have hsd : regTrk K D r ≠ drvTrk K D d hd := by
          intro h; have := congrArg Fin.val h; dsimp only [regTrk, drvTrk] at this; have := r.isLt
          omega
        have hst : regTrk K D r ≠ tmpTrk K D d hd := by
          intro h; have := congrArg Fin.val h; dsimp only [regTrk, tmpTrk] at this; have := r.isLt
          omega
        have hdt : drvTrk K D d hd ≠ tmpTrk K D d hd := by
          intro h; have := congrArg Fin.val h; dsimp only [drvTrk, tmpTrk] at this; omega
        have hdrv0 : encodeStateTracks hB ω scratch (drvTrk K D d hd) = [] := by
          rw [encodeStateTracks_drv]; exact hscr ⟨2 * d, by omega⟩ le_rfl
        have htmp0 : encodeStateTracks hB ω scratch (tmpTrk K D d hd) = [] := by
          rw [encodeStateTracks_tmp]; exact hscr ⟨2 * d + 1, by omega⟩ (by dsimp only; omega)
        have hrM : (encodeStateTracks hB ω scratch (regTrk K D r)).length ≤ M := by
          rw [encodeStateTracks_reg, length_stackToFin]
          exact hM r hlead.1
        have hcopy := copyTrack_bounded Ns hsd hst hdt (encodeStateTracks hB ω scratch)
          hdrv0 htmp0 hrM L
        rw [encodeStateTracks_reg] at hcopy
        have hlenR : (ω.1 r).length ≤ M := hM r hlead.1
        have hmul : (ω.1 r).length * (2 + (bodyPrimPoly bs).eval M) ≤
            M * (2 + (bodyPrimPoly bs).eval M) := Nat.mul_le_mul_right _ hlenR
        exact BoundedTrackRun.bind_le hcopy
          (fun L₂ ↦ compileLoop_while_bounded hB d hd bs hC hD'
            vars hro M (compileBody_safe_bounded hB vars M (d + 1) bs hC hD' hlead.2 hro)
            (ω.1 r) (hval r) ω hval hM scratch hscr L₂)
          (by simp only [safePrimPoly, eval_add, eval_mul, eval_ofNat, eval_X]; omega)
    | .rofLoop r bs, hC, hD, hlead, hro, ω, hval, hM, scratch, hscr, L => by
        rw [eval_rofLoop]
        dsimp only [compileTerm]
        have hd : d < D := by change d + (loopDepthBody bs + 1) ≤ D at hD; omega
        have hD' : d + 1 + loopDepthBody bs ≤ D := by
          change d + (loopDepthBody bs + 1) ≤ D at hD; omega
        have hsd : regTrk K D r ≠ drvTrk K D d hd := by
          intro h; have := congrArg Fin.val h; dsimp only [regTrk, drvTrk] at this; have := r.isLt
          omega
        have hst : regTrk K D r ≠ tmpTrk K D d hd := by
          intro h; have := congrArg Fin.val h; dsimp only [regTrk, tmpTrk] at this; have := r.isLt
          omega
        have hdt : drvTrk K D d hd ≠ tmpTrk K D d hd := by
          intro h; have := congrArg Fin.val h; dsimp only [drvTrk, tmpTrk] at this; omega
        have hdrv0 : encodeStateTracks hB ω scratch (drvTrk K D d hd) = [] := by
          rw [encodeStateTracks_drv]; exact hscr ⟨2 * d, by omega⟩ le_rfl
        have htmp0 : encodeStateTracks hB ω scratch (tmpTrk K D d hd) = [] := by
          rw [encodeStateTracks_tmp]; exact hscr ⟨2 * d + 1, by omega⟩ (by dsimp only; omega)
        have hrM : (encodeStateTracks hB ω scratch (regTrk K D r)).length ≤ M := by
          rw [encodeStateTracks_reg, length_stackToFin]
          exact hM r hlead.1
        have hcopy := copyRevTrack_bounded Ns hsd hst hdt (encodeStateTracks hB ω scratch)
          hdrv0 htmp0 hrM L
        have hrevFin : (encodeStateTracks hB ω scratch (regTrk K D r)).reverse =
            stackToFin hB (ω.1 r).reverse := by
          rw [encodeStateTracks_reg]
          simp [stackToFin, List.map_reverse]
        rw [hrevFin] at hcopy
        have hrevB : ∀ v ∈ (ω.1 r).reverse, v < B := fun v hv ↦ hval r v (List.mem_reverse.mp hv)
        have hlenR : (ω.1 r).reverse.length ≤ M := by
          rw [List.length_reverse]; exact hM r hlead.1
        have hmul : (ω.1 r).reverse.length * (2 + (bodyPrimPoly bs).eval M) ≤
            M * (2 + (bodyPrimPoly bs).eval M) := Nat.mul_le_mul_right _ hlenR
        exact BoundedTrackRun.bind_le hcopy
          (fun L₂ ↦ compileLoop_while_bounded hB d hd bs hC hD'
            vars hro M (compileBody_safe_bounded hB vars M (d + 1) bs hC hD' hlead.2 hro)
            (ω.1 r).reverse hrevB ω hval hM scratch hscr L₂)
          (by simp only [safePrimPoly, eval_add, eval_mul, eval_ofNat, eval_X]; omega)

  /-- `BodyList` companion to `compileTerm_safe_bounded`. -/
  theorem compileBody_safe_bounded {Ns K D B : ℕ} (hB : 0 < B) (vars : List (Fin K)) (M : ℕ)
      (d : ℕ) :
      (bs : BodyList (Fin K)) → (hC : maxConstBody bs ≤ B) → (hD : d + loopDepthBody bs ≤ D) →
        bs.LeadsOnlyIn vars → (∀ y ∈ vars, ¬ bs.writes y) →
        (idx : ℕ) → ∀ (ω : State (Fin K)), StateBoundedVal B ω →
          (∀ y ∈ vars, (ω.1 y).length ≤ M) →
        ∀ (scratch : Fin (2 * D) → List (Fin B)),
          (∀ k : Fin (2 * D), 2 * d ≤ k.val → scratch k = []) →
          ∀ L : ℕ,
            BoundedTrackRun (compileBody (Ns := Ns) hB d bs idx hC hD) ((bodyPrimPoly bs).eval M)
              (encodeStateTracks hB ω scratch) L ()
              (encodeStateTracks hB (eval (bs.select idx) ω) scratch)
    | .single b, hC, hD, hlead, hro, _, ω, hval, hM, scratch, hscr, L =>
        compileTerm_safe_bounded hB vars M d b hC hD hlead hro ω hval hM scratch hscr L
    | .cons b rest, hC, hD, hlead, hro, 0, ω, hval, hM, scratch, hscr, L => by
        have h1 := compileTerm_safe_bounded (Ns := Ns) hB vars M d b
          ((le_max_left _ _).trans hC)
          ((Nat.add_le_add_left (loopDepthBody_cons_left b rest) d).trans hD)
          hlead.1 (fun y hy hw ↦ hro y hy (.inl hw)) ω hval hM scratch hscr L
        exact h1.mono (by simp [bodyPrimPoly])
    | .cons b rest, hC, hD, hlead, hro, j + 1, ω, hval, hM, scratch, hscr, L => by
        have h1 := compileBody_safe_bounded (Ns := Ns) hB vars M d rest
          ((le_max_right _ _).trans hC)
          ((Nat.add_le_add_left (loopDepthBody_cons_right b rest) d).trans hD)
          hlead.2 (fun y hy hw ↦ hro y hy (.inr hw)) j ω hval hM scratch hscr L
        exact h1.mono (by simp [bodyPrimPoly])
end

/-- Top-level polynomial primitive-budget bound for a `ForNo` term `t : RawTerm (Fin K)`. -/
@[expose]
noncomputable def topPrimPoly {K : ℕ} : RawTerm (Fin K) → Polynomial ℕ
  | .skip => 1
  | .push _ _ => 6
  | .pop _ _ => 6
  | .seq t₁ t₂ => topPrimPoly t₁ + (topPrimPoly t₂).comp (topDimPoly t₁)
  | .ifEq _ _ b => 4 + topPrimPoly b
  | .normal _ b => safePrimPoly b
  | .forLoop _ _ => 1
  | .rofLoop _ _ => 1

/-- Correctness and polynomial primitive-budget bound of `compileTerm` on any top-level `ForNo`
term `t : RawTerm (Fin K)`. -/
theorem compileTerm_forNo_bounded {Ns K D B : ℕ} (hB : 0 < B) :
    (t : RawTerm (Fin K)) → (ht : t.IsForNo) → (hC : maxConst t ≤ B) → (hD : 0 + loopDepth t ≤ D) →
      ∀ (ω : State (Fin K)), StateBoundedVal B ω → ∀ L : ℕ,
        BoundedTrackRun (compileTerm (Ns := Ns) hB 0 t hC hD) ((topPrimPoly t).eval (stateDim ω))
          (encodeStateTracks hB ω (fun _ ↦ [])) L ()
          (encodeStateTracks hB (eval t ω) (fun _ ↦ []))
  | .skip, _, hC, hD, ω, _, L => by
      rw [eval_skip]
      simpa [compileTerm, topPrimPoly] using noop_bounded Ns
        (encodeStateTracks hB ω (fun _ ↦ [])) L
  | .push n r, _, hC, hD, ω, hval, L =>
      (compilePush_bounded hB (Nat.lt_of_succ_le hC) r ω hval (fun _ ↦ []) L).mono
        (by simp [topPrimPoly])
  | .pop n r, _, hC, hD, ω, hval, L => by
      simpa [compileTerm, topPrimPoly] using
        compilePop_bounded hB (Nat.lt_of_succ_le hC) r ω hval (fun _ ↦ []) L
  | .seq t₁ t₂, ht, hC, hD, ω, hval, L => by
      rw [eval_seq]
      simp only [compileTerm, topPrimPoly, eval_add, eval_comp]
      have ht₁ : t₁.IsForNo := ⟨ht.1.1, ht.2.1.1, ht.2.2.1⟩
      have ht₂ : t₂.IsForNo := ⟨ht.1.2, ht.2.1.2, ht.2.2.2⟩
      have h1 := compileTerm_forNo_bounded (Ns := Ns) hB t₁ ht₁ ((le_max_left _ _).trans hC)
        ((Nat.add_le_add_left (loopDepth_seq_left t₁ t₂) 0).trans hD) ω hval L
      have hval1 : StateBoundedVal B (eval t₁ ω) :=
        eval_preserves_boundedVal t₁ ((le_max_left _ _).trans hC) ω hval
      have hdim1 : stateDim (eval t₁ ω) ≤ (topDimPoly t₁).eval (stateDim ω) :=
        stateDim_eval_forNo_le t₁ ht₁ ω
      have hmono :
          (topPrimPoly t₁).eval (stateDim ω) + (topPrimPoly t₂).eval (stateDim (eval t₁ ω)) ≤
            (topPrimPoly t₁).eval (stateDim ω) +
              (topPrimPoly t₂).eval ((topDimPoly t₁).eval (stateDim ω)) :=
        Nat.add_le_add_left ((topPrimPoly t₂).monotone_eval hdim1) _
      exact BoundedTrackRun.bind_le h1
        (fun L₂ ↦ compileTerm_forNo_bounded hB t₂ ht₂ ((le_max_right _ _).trans hC)
          ((Nat.add_le_add_left (loopDepth_seq_right t₁ t₂) 0).trans hD)
          (eval t₁ ω) hval1 L₂)
        hmono
  | .ifEq r n b, ht, hC, hD, (φ, c), hval, L => by
      have hn : n < B := Nat.lt_of_succ_le ((le_max_left _ _).trans hC)
      have hpeek : BoundedTrackRun (peekTrack Ns (regTrk K D r)) 3
          (encodeStateTracks hB (φ, c) (fun _ ↦ [])) L
          ((stackToFin hB (φ r)).head?) (encodeStateTracks hB (φ, c) (fun _ ↦ [])) := by
        have hp := peekTrack_bounded Ns (regTrk K D r)
          (encodeStateTracks hB (φ, c) (fun _ ↦ [])) L
        rw [encodeStateTracks_reg] at hp
        exact hp
      have hiff := head?_stackToFin hB (hval r) n hn
      simp only [compileTerm, topPrimPoly, eval_add, eval_ofNat]
      by_cases htop : (stackToFin hB (φ r)).head? = some ⟨n, hn⟩
      · have htop' : (φ r).head? = some n := hiff.mp htop
        have hev : eval (.ifEq r n b) (φ, c) = eval b (φ, c) := by
          rw [eval_ifEq]; simp [htop']
        rw [hev]
        exact BoundedTrackRun.bind_le (P₂ := (topPrimPoly b).eval (stateDim (φ, c))) hpeek
          fun L₂ ↦ by
            simp only [htop, ↓reduceIte]
            exact compileTerm_forNo_bounded hB b ⟨ht.1, ht.2.1.2, ht.2.2⟩
              ((le_max_right _ _).trans hC) hD (φ, c) hval L₂
      · have htop' : (φ r).head? ≠ some n := mt hiff.mpr htop
        have hev : eval (.ifEq r n b) (φ, c) = (φ, c) := by
          rw [eval_ifEq]; simp [htop']
        rw [hev]
        exact BoundedTrackRun.bind_le (P₂ := 1) hpeek fun L₂ ↦ by
          simp only [htop, ↓reduceIte]
          exact noop_bounded Ns (encodeStateTracks hB (φ, c) (fun _ ↦ [])) L₂
  | .normal vars b, ht, hC, hD, ω, hval, L => by
      rw [eval_normal]
      exact compileTerm_safe_bounded hB vars (stateDim ω) 0 b hC hD ht.2.2.1.2 ht.2.2.1.1 ω hval
        (fun y _ ↦ length_le_stateDim ω y) (fun _ ↦ []) (fun _ _ ↦ rfl) L
  | .forLoop _ _, ht, _, _, _, _, _ | .rofLoop _ _, ht, _, _, _, _, _ => False.elim ht.1

end Compiler

/-! ## 3. Proof of Theorem 3 (`theorem:forno_fptime_sound`) -/

/-- **Theorem 3 (`theorem:forno_fptime_sound`, `fornoCorrect_possibileNuovaVersione.tex:7-9`)**:
for every `ForNo` term `t` over any register type `Reg` with decidable equality, if `t` computes
$f : \mathrm{Sym}^* \to \mathrm{Sym}^*$, then $f \in \mathsf{FPTIME}$. -/
theorem theorem_3_forno_fptime_sound {Reg Sym : Type*} [DecidableEq Reg] [Fintype Sym]
    {t : RawTerm Reg} {inReg outReg : Reg} {enc : Encoding Sym}
    {f : List Sym → List Sym} (ht : t.IsForNo) (hcomp : Computes t inReg outReg enc f) :
    InFPTIME f := by
  rcases exists_fin_forNo_computes ht hcomp with
    ⟨K, _hK, tFin, inIdx, outIdx, htFin, hcompFin⟩
  let Ns := Fintype.card Sym
  let D := loopDepth tFin
  let B := max Ns (maxConst tFin) + 1
  have hB : 0 < B := Nat.succ_pos _
  have hSymB : Ns ≤ B := (le_max_left _ _).trans (Nat.le_succ _)
  have hC : maxConst tFin ≤ B := (le_max_right _ _).trans (Nat.le_succ _)
  have hD : 0 + loopDepth tFin ≤ D := by simp [D]
  let topM : SubTM Ns (nTrkOf K D) B Unit :=
    ((initEncode hSymB (regTrk K D inIdx)).bind fun _ ↦
      compileTerm hB 0 tFin hC hD).bind fun _ ↦
      finalDecode Ns (regTrk K D outIdx)
  let M : TuringMachine Sym := topM.toTM enc
  let Ppoly : Polynomial ℕ := topPrimPoly tFin
  let totalPoly : Polynomial ℕ :=
    (2 * X + 1) + (Ppoly + 1) * (2 * (X + 1 + Ppoly) + 1)
  rw [inFPTIME_iff]
  refine ⟨M, totalPoly, fun w ↦ ?_⟩
  rcases initEncode_yields_tracks enc (NTrk := nTrkOf K D) hSymB (regTrk K D inIdx) w with
    ⟨st₁, hst₁, hwf₀, hy₁⟩
  let ω₀ := initInputState enc inIdx w
  have hS₀eq :
      Function.update (fun _ : Fin (nTrkOf K D) ↦ ([] : List (Fin B))) (regTrk K D inIdx)
        (w.map fun a ↦ ⟨(enc a).val, (enc a).isLt.trans_le hSymB⟩) =
      encodeStateTracks hB ω₀ (fun _ : Fin (2 * D) ↦ []) := by
    funext t
    by_cases ht : t = regTrk K D inIdx
    · subst ht
      rw [Function.update_self, encodeStateTracks_reg]
      simp only [ω₀, initInputState_fst, Function.update_self]
      exact (stackToFin_encodeWord hB hSymB enc w).symm
    · rw [Function.update_of_ne ht]
      simp only [encodeStateTracks]
      split_ifs with htK htEq
      · have hne : (⟨t.val, htK⟩ : Fin K) ≠ inIdx :=
          fun h ↦ ht (Fin.ext (congrArg (fun x : Fin K ↦ x.val) h))
        simp [ω₀, initInputState_fst, Function.update_of_ne hne]
      · simp [ω₀, initInputState_snd]
      · rfl
  rw [hS₀eq] at hwf₀ hy₁
  have hval₀ : StateBoundedVal B ω₀ := stateBoundedVal_initInputState hSymB enc inIdx w
  rcases (computes_iff.mp hcompFin) w with ⟨φ_end, hevalEnd, houtEnd⟩
  have hevalEq : eval tFin ω₀ = (φ_end, 0) := (eval_iff tFin).mp hevalEnd
  rcases compileTerm_forNo_bounded (Ns := Ns) (D := D) hB tFin htFin hC hD ω₀ hval₀
      (max 1 w.length) hwf₀ with ⟨L₁, st₂, hwf₁, hL₁, hst₂, hy₂⟩
  rw [stateDim_initInputState] at hL₁ hst₂
  rw [hevalEq] at hwf₁ hy₂
  have houtTrack :
      encodeStateTracks hB (φ_end, 0) (fun _ : Fin (2 * D) ↦ []) (regTrk K D outIdx) =
        (f w).map fun a ↦ ⟨(enc a).val, (enc a).isLt.trans_le hSymB⟩ := by
    rw [encodeStateTracks_reg]; dsimp only; rw [houtEnd, stackToFin_encodeWord hB hSymB]
  have hy₃ := finalDecode_yields_tracks enc hSymB (regTrk K D outIdx)
    (encodeStateTracks hB (φ_end, 0) (fun _ : Fin (2 * D) ↦ [])) L₁ hwf₁ (f w) houtTrack
  have hy12 := SubTM.Yields.bind (m₂ := fun _ ↦ compileTerm hB 0 tFin hC hD) hy₁ hy₂
  have hyAll := SubTM.Yields.bind (m₂ := fun _ ↦ finalDecode Ns (regTrk K D outIdx)) hy12 hy₃
  have htmYields := topM.toTM_yieldsIn_word enc hyAll
  refine ⟨st₁ + st₂ + (2 * L₁ + 1), ?_, htmYields⟩
  let P := Ppoly.eval w.length
  have hb₂ : st₂ ≤ P * (2 * (w.length + 1 + P) + 1) :=
    hst₂.trans (Nat.mul_le_mul_left P (by dsimp only [P, Ppoly]; omega))
  simp only [totalPoly, eval_add, eval_mul, eval_ofNat, eval_one, eval_X]
  change st₁ + st₂ + (2 * L₁ + 1) ≤
    (2 * w.length + 1) + (P + 1) * (2 * (w.length + 1 + P) + 1)
  have hmul : P * (2 * (w.length + 1 + P) + 1) + (2 * (w.length + 1 + P) + 1) =
      (P + 1) * (2 * (w.length + 1 + P) + 1) := by
    rw [Nat.add_mul, Nat.one_mul]
  dsimp only [P, Ppoly] at hb₂ hmul ⊢
  omega

/-- Class-level soundness: every `ForNoComputable` word function belongs to `InFPTIME`. -/
theorem forNoComputable_imp_inFPTIME {Sym : Type*} [Fintype Sym] {f : List Sym → List Sym}
    (hf : ForNoComputable f) : InFPTIME f := by
  rw [forNoComputable_iff] at hf
  rcases hf with ⟨t, inReg, outReg, enc, ht, hcomp⟩
  exact theorem_3_forno_fptime_sound ht hcomp

end Papers.arxiv_2506_03382
