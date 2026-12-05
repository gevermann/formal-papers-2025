module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jérôme Guyot, Samuel Jaques, "On the
   Addressability Problem on CSS Codes", arXiv:2502.13889, https://arxiv.org/abs/2502.13889,
   DOI: https://doi.org/10.22331/q-2026-06-30-2145. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_13889.Asymptotics
public import Papers.arxiv_2502_13889.Permutations
public import Papers.arxiv_2502_13889.CliffordBase
import Mathlib.LinearAlgebra.Matrix.Transvection

/-!
# Section 5.2 (Part 2): Permutation-Addressability No-Go for `SWAP` and `CNOT`

This module formalizes Theorem `thm no swap by swap` (`main.tex:930-942`), Remark
`remark cnots by swaps` (`main.tex:945-951`), and Corollary `coro style` bullets 1 and 3
(`main.tex:953-972`) of Guyot and Jaques, *On the Addressability Problem on CSS Codes*.

## Main results

- `quditSWAP`, `quditSWAP_zmod2`, `placeUnitary_quditSWAP`, `permUnitary_nonCollinear`.
- `logicalDim_factorial_le_of_permAddressable_swap`, `not_permAddressable_swap_of_rate_sum_gt_one`:
  Theorem `thm no swap by swap` (`main.tex:930-942`).
- `gateSWAP_eq_three_CNOT`, `isAddressable_gateSWAP_of_gateCNOT`,
  `not_permAddressable_cnot_of_rate_sum_gt_one`: Remark `remark cnots by swaps`
  (`main.tex:945-951`).
- `not_permAddressable_swap_of_rate_gt_one_third`: Corollary `coro style`, bullet 1
  (`main.tex:957, 965-966`).
- `linearBasisUnitary`, `exists_logicalAction_linearBasisUnitary_of_gateCNOT`,
  `not_permAddressable_cnot_of_rate_gt_sqrt_log`: Corollary `coro style`, bullet 3
  (`main.tex:961, 970-971`).
-/

open scoped Matrix ComplexOrder Nat
open InformationTheory Coding TauCeti

namespace Papers.arxiv_2502_13889

public section

/-! ### 1. Logical permutations and Theorem `thm no swap by swap` -/

/-- The two-qudit SWAP gate over an arbitrary finite alphabet `F`. -/
noncomputable def quditSWAP (F : Type*) [Fintype F] : UnitaryOp F (Fin 2) :=
  permUnitary F (Equiv.swap (0 : Fin 2) 1)

theorem quditSWAP_apply {F : Type*} [Fintype F] (ψ : QuditSpace F (Fin 2))
    (x : Fin 2 → F) :
    (quditSWAP F ψ).ofLp x = ψ.ofLp (x ∘ Equiv.swap 0 1) :=
  permUnitary_apply (Equiv.swap (0 : Fin 2) 1) ψ x

private lemma placeUnitary_apply_of_comp {F : Type*} [Fintype F] {p k : ℕ}
    (t : Fin p ↪ Fin k) (U : UnitaryOp F (Fin p)) (f : (Fin p → F) → (Fin p → F))
    (hU : ∀ (v : QuditSpace F (Fin p)) (a : Fin p → F), (U v).ofLp a = v.ofLp (f a))
    (ψ : QuditSpace F (Fin k)) (y : Fin k → F) :
    (placeUnitary t U ψ).ofLp y = ψ.ofLp (mergeTuple t (f (y ∘ t)) y) := by
  classical
  rw [placeUnitary_apply_sum]
  simp_rw [hU]
  rw [Finset.sum_eq_single (f (y ∘ t))]
  · simp [EuclideanSpace.single]
  · intro a _ hne; simp [EuclideanSpace.single, Ne.symm hne]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem quditSWAP_zmod2 : quditSWAP (ZMod 2) = gateSWAP := by
  ext ψ x
  rw [quditSWAP_apply, gateSWAP_apply]

/-- Placing `quditSWAP F` on `t : Fin 2 ↪ Fin k` produces the logical transposition
`permUnitary F (Equiv.swap (t 0) (t 1))`. -/
theorem placeUnitary_quditSWAP {F : Type*} [Fintype F] {k : ℕ}
    (t : Fin 2 ↪ Fin k) :
    placeUnitary t (quditSWAP F) = permUnitary F (Equiv.swap (t 0) (t 1)) := by
  classical
  ext ψ y
  rw [placeUnitary_apply_of_comp t (quditSWAP F) (fun a ↦ a ∘ Equiv.swap 0 1) quditSWAP_apply,
    permUnitary_apply]
  refine congrArg ψ.ofLp ?_
  ext j
  by_cases h0 : j = t 0
  · subst h0
    rw [mergeTuple_apply_emb]
    simp [Equiv.swap_apply_left]
  · by_cases h1 : j = t 1
    · subst h1
      rw [mergeTuple_apply_emb]
      simp [Equiv.swap_apply_right]
    · have hnot : j ∉ Finset.univ.image t := by
        intro hmem
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
        fin_cases i
        · exact h0 hi.symm
        · exact h1 hi.symm
      rw [mergeTuple_apply_not_mem _ _ _ hnot]
      simp [Equiv.swap_apply_of_ne_of_ne h0 h1]

/-- Distinct qudit-permutation unitaries `permUnitary F σ₁` and `permUnitary F σ₂` are
non-collinear (do not agree up to any unit-modulus global phase). -/
theorem permUnitary_nonCollinear {F ι : Type*} [Field F] [Fintype F]
    [Fintype ι] [DecidableEq ι] {σ₁ σ₂ : Equiv.Perm ι} (hne : σ₁ ≠ σ₂)
    (c : ℂ) (hc : ‖c‖ = 1) :
    permUnitary F σ₁ ≠ smulUnitary c hc (permUnitary F σ₂) := by
  classical
  intro heq
  have hex : ∃ i : ι, σ₁ i ≠ σ₂ i := by
    by_contra hall
    push Not at hall
    exact hne (Equiv.ext hall)
  obtain ⟨i, hi⟩ := hex
  let x : ι → F := Pi.single i (1 : F)
  let y : ι → F := Pi.single (σ₁ i) (1 : F)
  have hval := congrArg
    (fun (U : UnitaryOp F ι) ↦ (U (EuclideanSpace.single x (1 : ℂ))).ofLp y) heq
  simp only [permUnitary_apply, smulUnitary_apply, PiLp.smul_apply, smul_eq_mul] at hval
  have h1 : y ∘ σ₁ = x := by
    ext j
    simp only [Function.comp_apply, y, x, Pi.single_apply]
    by_cases hj : j = i
    · subst hj; simp
    · have hne' : σ₁ j ≠ σ₁ i := fun h ↦ hj (σ₁.injective h)
      simp [hj, hne']
  have h2 : y ∘ σ₂ ≠ x := by
    intro h
    have h_at := congrFun h i
    simp only [Function.comp_apply, y, x, Pi.single_apply, ↓reduceIte] at h_at
    have hne' : σ₂ i ≠ σ₁ i := hi.symm
    simp only [hne', ↓reduceIte] at h_at
    exact zero_ne_one h_at
  have heval1 : (EuclideanSpace.single x (1 : ℂ)).ofLp (y ∘ σ₁) = 1 := by
    rw [h1]; simp [EuclideanSpace.single]
  have heval2 : (EuclideanSpace.single x (1 : ℂ)).ofLp (y ∘ σ₂) = 0 := by
    simp [EuclideanSpace.single, h2]
  rw [heval1, heval2, mul_zero] at hval
  exact one_ne_zero hval

/-- If `quditSWAP F` is `permUnitarySet`-addressable on `(Q, B)` and `3 ≤ Q.minDistance`, then
`Q.logicalDim! ≤ n! / max (dim xCode) (dim zCode)!`. -/
theorem logicalDim_factorial_le_of_permAddressable_swap {F mX mZ ι : Type*}
    [Field F] [Fintype F] [DecidableEq F] [Fintype mX] [Fintype mZ] [Fintype ι] [DecidableEq ι]
    (Q : CSSCode F mX mZ ι) (hd : 3 ≤ Q.minDistance) (B : CSSLogicalBasis Q)
    (haddr : IsAddressable B (permUnitarySet F ι) (quditSWAP F)) :
    Q.logicalDim.factorial ≤
      (Fintype.card ι).factorial /
        (max (Module.finrank F Q.xCode) (Module.finrank F Q.zCode)).factorial := by
  classical
  have hall : ∀ σ : Equiv.Perm (Fin Q.logicalDim),
      ∃ τ : Equiv.Perm ι, HasLogicalAction B (permUnitary F τ) (permUnitary F σ) := by
    intro σ
    induction σ using Equiv.Perm.swap_induction_on with
    | one =>
      refine ⟨1, ?_⟩
      rw [permUnitary_one, permUnitary_one]
      exact ⟨fun _ hψ ↦ hψ, fun _ ↦ rfl⟩
    | swap_mul f a b hab ih =>
      obtain ⟨τf, hτf⟩ := ih
      let t : Fin 2 ↪ Fin Q.logicalDim :=
        ⟨fun i ↦ if i = 0 then a else b, by
          intro i j hij
          fin_cases i <;> fin_cases j <;> simp_all⟩
      obtain ⟨G, ⟨τs, rfl⟩, hGs⟩ := haddr t
      have ht : placeUnitary t (quditSWAP F) = permUnitary F (Equiv.swap a b) := by
        rw [placeUnitary_quditSWAP]
        have h0 : t 0 = a := rfl
        have h1 : t 1 = b := rfl
        rw [h0, h1]
      rw [ht] at hGs
      refine ⟨τs * τf, ?_⟩
      rw [permUnitary_mul, permUnitary_mul]
      exact hGs.comp hτf
  let S : Finset (UnitaryOp F (Fin Q.logicalDim)) :=
    Finset.univ.image (fun σ : Equiv.Perm (Fin Q.logicalDim) ↦ permUnitary F σ)
  have hcardS : S.card = Q.logicalDim.factorial := by
    rw [Finset.card_image_of_injective]
    · rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    · intro σ₁ σ₂ heq
      by_contra hne
      have h1 : smulUnitary (1 : ℂ) norm_one (permUnitary F σ₂) = permUnitary F σ₂ := by
        ext ψ y; simp
      exact permUnitary_nonCollinear hne 1 norm_one (heq.trans h1.symm)
  have hnoncol : ∀ U ∈ S, ∀ V ∈ S, U ≠ V → ∀ (c : ℂ) (hc : ‖c‖ = 1), U ≠ smulUnitary c hc V := by
    intro U hU V hV hne c hc
    obtain ⟨σ₁, _, rfl⟩ := Finset.mem_image.mp hU
    obtain ⟨σ₂, _, rfl⟩ := Finset.mem_image.mp hV
    exact permUnitary_nonCollinear (fun h ↦ hne (congrArg (permUnitary F) h)) c hc
  have himpl : ∀ U ∈ S, ∃ τ : Equiv.Perm ι, HasLogicalActionUpToPhase B (permUnitary F τ) U := by
    intro U hU
    obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hU
    obtain ⟨τ, hτ⟩ := hall σ
    exact ⟨τ, hτ.toUpToPhase⟩
  rw [← hcardS]
  exact card_basis_nonCollinear_perm_le hd B S hnoncol himpl

/-- **Theorem `thm no swap by swap` (repaired with uniform gap `ε > 0`)** (`main.tex:930-942`):
On any family of qudit CSS codes `Q n` of physical length `n`, minimum distance `≥ 3`, and
`codeRate (Q n) + max (classicalCodeRate xCode) (classicalCodeRate zCode) ≥ 1 + ε` eventually,
for all sufficiently large `n` and every logical basis `B`, `quditSWAP F` is NOT
`permUnitarySet`-addressable. -/
theorem not_permAddressable_swap_of_rate_sum_gt_one {F : Type*}
    [Field F] [Fintype F] [DecidableEq F]
    {mX mZ : ℕ → Type*} [∀ n, Fintype (mX n)] [∀ n, Fintype (mZ n)]
    (Q : ∀ n : ℕ, CSSCode F (mX n) (mZ n) (Fin n))
    {ε : ℝ} (hε : 0 < ε) (n₁ : ℕ)
    (hd : ∀ n ≥ n₁, 3 ≤ (Q n).minDistance)
    (hrate : ∀ n ≥ n₁, (1 : ℝ) + ε ≤
      codeRate (Q n) + max (classicalCodeRate (Q n).xCode) (classicalCodeRate (Q n).zCode)) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ B : CSSLogicalBasis (Q n),
      ¬ IsAddressable B (permUnitarySet F (Fin n)) (quditSWAP F) := by
  let a : ℕ → ℕ := fun n ↦ (Q n).logicalDim
  let b : ℕ → ℕ := fun n ↦ max (Module.finrank F (Q n).xCode) (Module.finrank F (Q n).zCode)
  have hb_le : ∀ n ≥ n₁, b n ≤ n := by
    intro n _
    dsimp [b]
    refine max_le ?_ ?_
    · simpa [Module.finrank_fin_fun] using Submodule.finrank_le (Q n).xCode
    · simpa [Module.finrank_fin_fun] using Submodule.finrank_le (Q n).zCode
  have hrate_ab : ∀ n ≥ max n₁ 1,
      (1 : ℝ) + ε ≤ (a n : ℝ) / (n : ℝ) + (b n : ℝ) / (n : ℝ) := by
    intro n hn
    have hn1 : n₁ ≤ n := le_trans (le_max_left _ _) hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (le_trans (le_max_right _ _) hn)
    have hcr : codeRate (Q n) = (a n : ℝ) / (n : ℝ) := by
      simp [codeRate_eq_div, a]
    have hmax : max (classicalCodeRate (Q n).xCode) (classicalCodeRate (Q n).zCode) =
        (b n : ℝ) / (n : ℝ) := by
      simp only [classicalCodeRate_eq_div, Fintype.card_fin, b]
      rw [max_div_div_right (le_of_lt hn_pos), Nat.cast_max]
    rw [← hcr, ← hmax]
    exact hrate n hn1
  obtain ⟨n₀, hn₀⟩ := eventually_factorial_div_lt_factorial hε (max n₁ 1)
    (fun n hn ↦ hb_le n (le_trans (le_max_left _ _) hn)) hrate_ab
  refine ⟨max n₀ n₁, fun n hn B haddr ↦ ?_⟩
  have hle := logicalDim_factorial_le_of_permAddressable_swap (Q n)
    (hd n (le_trans (le_max_right _ _) hn)) B haddr
  simp only [Fintype.card_fin] at hle
  have hlt := hn₀ n (le_trans (le_max_left _ _) hn)
  exact not_lt_of_ge hle hlt

/-! ### 2. Remark `remark cnots by swaps` (`SWAP = 3 CNOT`) -/

/-- **Remark `remark cnots by swaps`** (`main.tex:945-951`):
Three alternating `CNOT` gates synthesize `SWAP`:
`SWAP = CNOT_{0,1} ∘ CNOT_{1,0} ∘ CNOT_{0,1}`. -/
theorem gateSWAP_eq_three_CNOT :
    gateSWAP =
      compUnitary gateCNOT
        (compUnitary
          (placeUnitary ⟨Equiv.swap (0 : Fin 2) 1, (Equiv.swap (0 : Fin 2) 1).injective⟩ gateCNOT)
          gateCNOT) := by
  let s : Fin 2 ↪ Fin 2 := ⟨Equiv.swap (0 : Fin 2) 1, (Equiv.swap (0 : Fin 2) 1).injective⟩
  have hmerge : ∀ (u v : Fin 2 → ZMod 2), mergeTuple s u v = u ∘ Equiv.swap 0 1 := by
    intro u v; ext j
    fin_cases j
    · change mergeTuple s u v (s 1) = u 1
      exact mergeTuple_apply_emb s u v 1
    · change mergeTuple s u v (s 0) = u 0
      exact mergeTuple_apply_emb s u v 0
  ext ψ x
  rw [gateSWAP_apply, compUnitary_apply, gateCNOT_apply, compUnitary_apply,
    placeUnitary_apply_of_comp s gateCNOT (fun a i ↦ if i = 0 then a 0 else a 1 + a 0)
      gateCNOT_apply, gateCNOT_apply]
  refine congrArg ψ.ofLp ?_
  ext i
  rw [hmerge]
  rcases zmod2_cases (x 0) with h0 | h0 <;> rcases zmod2_cases (x 1) with h1 | h1 <;>
    fin_cases i <;>
    · simp only [s, Function.comp_apply, Function.Embedding.coeFn_mk, Equiv.swap_apply_left,
        Equiv.swap_apply_right, ↓reduceIte, Fin.isValue, Fin.zero_eta, Fin.mk_one, one_ne_zero,
        h0, h1]
      decide

/-- Placing `gateSWAP` on any ordered pair `t : Fin 2 ↪ Fin k` decomposes into three placed
`gateCNOT` gates. -/
theorem placeUnitary_gateSWAP_eq_three_CNOT {k : ℕ} (t : Fin 2 ↪ Fin k) :
    placeUnitary t gateSWAP =
      compUnitary (placeUnitary t gateCNOT)
        (compUnitary
          (placeUnitary
            ((⟨Equiv.swap (0 : Fin 2) 1, (Equiv.swap (0 : Fin 2) 1).injective⟩ :
              Fin 2 ↪ Fin 2).trans t)
            gateCNOT)
          (placeUnitary t gateCNOT)) := by
  let s : Fin 2 ↪ Fin 2 := ⟨Equiv.swap (0 : Fin 2) 1, (Equiv.swap (0 : Fin 2) 1).injective⟩
  have hnest : placeUnitary t (placeUnitary s gateCNOT) = placeUnitary (s.trans t) gateCNOT := by
    ext ψ y
    rw [placeUnitary_apply_of_comp t (placeUnitary s gateCNOT)
      (fun a ↦ mergeTuple s (fun i ↦ if i = 0 then a (s 0) else a (s 1) + a (s 0)) a)
      (fun v a ↦ placeUnitary_apply_of_comp s gateCNOT
        (fun b i ↦ if i = 0 then b 0 else b 1 + b 0) gateCNOT_apply v a),
      placeUnitary_apply_of_comp (s.trans t) gateCNOT
        (fun b i ↦ if i = 0 then b 0 else b 1 + b 0) gateCNOT_apply]
    refine congrArg ψ.ofLp ?_
    ext j
    by_cases h0 : j = t 0
    · subst h0
      have hL : (mergeTuple t (mergeTuple s (fun i ↦ if i = 0 then (y ∘ t) (s 0) else
          (y ∘ t) (s 1) + (y ∘ t) (s 0)) (y ∘ t)) y) (t 0) =
          (y (t 0) + y (t 1)) := by
        rw [mergeTuple_apply_emb]
        have hs1 : s 1 = 0 := rfl
        rw [← hs1, mergeTuple_apply_emb]
        simp [s]
      have hR : (mergeTuple (s.trans t) (fun i ↦ if i = 0 then y ((s.trans t) 0) else
          y ((s.trans t) 1) + y ((s.trans t) 0)) y) (t 0) =
          (y (t 0) + y (t 1)) := by
        have hst1 : (s.trans t) 1 = t 0 := rfl
        rw [← hst1, mergeTuple_apply_emb]
        simp [s]
      exact hL.trans hR.symm
    · by_cases h1 : j = t 1
      · subst h1
        have hL : (mergeTuple t (mergeTuple s (fun i ↦ if i = 0 then (y ∘ t) (s 0) else
            (y ∘ t) (s 1) + (y ∘ t) (s 0)) (y ∘ t)) y) (t 1) = y (t 1) := by
          rw [mergeTuple_apply_emb]
          have hs0 : s 0 = 1 := rfl
          rw [← hs0, mergeTuple_apply_emb]
          simp [s]
        have hR : (mergeTuple (s.trans t) (fun i ↦ if i = 0 then y ((s.trans t) 0) else
            y ((s.trans t) 1) + y ((s.trans t) 0)) y) (t 1) = y (t 1) := by
          have hst0 : (s.trans t) 0 = t 1 := rfl
          rw [← hst0, mergeTuple_apply_emb]
          simp [s]
        exact hL.trans hR.symm
      · have hnot1 : j ∉ Finset.univ.image t := by
          intro hmem; obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
          fin_cases i
          · exact h0 hi.symm
          · exact h1 hi.symm
        have hnot2 : j ∉ Finset.univ.image (s.trans t) := by
          intro hmem; obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
          fin_cases i
          · exact h1 hi.symm
          · exact h0 hi.symm
        rw [mergeTuple_apply_not_mem _ _ _ hnot1, mergeTuple_apply_not_mem _ _ _ hnot2]
  rw [gateSWAP_eq_three_CNOT, placeUnitary_comp, placeUnitary_comp, hnest]

/-- If `P` is closed under composition and `gateCNOT` is `P`-addressable, then `gateSWAP` is
`P`-addressable (`main.tex:945-951`). -/
theorem isAddressable_gateSWAP_of_gateCNOT {mX mZ ι : Type*} [Fintype mX] [Fintype mZ]
    [Fintype ι] [DecidableEq ι] {Q : CSSCode (ZMod 2) mX mZ ι} {B : CSSLogicalBasis Q}
    {P : Set (UnitaryOp (ZMod 2) ι)} (hP : ∀ G₁ ∈ P, ∀ G₂ ∈ P, compUnitary G₁ G₂ ∈ P)
    (hCNOT : IsAddressable B P gateCNOT) :
    IsAddressable B P gateSWAP := by
  intro t
  let s : Fin 2 ↪ Fin 2 := ⟨Equiv.swap (0 : Fin 2) 1, (Equiv.swap (0 : Fin 2) 1).injective⟩
  obtain ⟨G₁, hG₁P, hG₁⟩ := hCNOT t
  obtain ⟨G₂, hG₂P, hG₂⟩ := hCNOT (s.trans t)
  refine ⟨compUnitary G₁ (compUnitary G₂ G₁), hP G₁ hG₁P _ (hP G₂ hG₂P G₁ hG₁P), ?_⟩
  rw [placeUnitary_gateSWAP_eq_three_CNOT t]
  exact hG₁.comp (hG₂.comp hG₁)

/-- **Remark `remark cnots by swaps` consequence** (`main.tex:950`):
Under the hypotheses of `thm no swap by swap` over `ZMod 2`, `gateCNOT` is not
`permUnitarySet`-addressable either. -/
theorem not_permAddressable_cnot_of_rate_sum_gt_one
    {mX mZ : ℕ → Type*} [∀ n, Fintype (mX n)] [∀ n, Fintype (mZ n)]
    (Q : ∀ n : ℕ, CSSCode (ZMod 2) (mX n) (mZ n) (Fin n))
    {ε : ℝ} (hε : 0 < ε) (n₁ : ℕ)
    (hd : ∀ n ≥ n₁, 3 ≤ (Q n).minDistance)
    (hrate : ∀ n ≥ n₁, (1 : ℝ) + ε ≤
      codeRate (Q n) + max (classicalCodeRate (Q n).xCode) (classicalCodeRate (Q n).zCode)) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ B : CSSLogicalBasis (Q n),
      ¬ IsAddressable B (permUnitarySet (ZMod 2) (Fin n)) gateCNOT := by
  obtain ⟨n₀, hn₀⟩ := not_permAddressable_swap_of_rate_sum_gt_one Q hε n₁ hd hrate
  refine ⟨n₀, fun n hn B hCNOT ↦ ?_⟩
  have hP : ∀ G₁ ∈ permUnitarySet (ZMod 2) (Fin n), ∀ G₂ ∈ permUnitarySet (ZMod 2) (Fin n),
      compUnitary G₁ G₂ ∈ permUnitarySet (ZMod 2) (Fin n) := by
    rintro _ ⟨τ₁, rfl⟩ _ ⟨τ₂, rfl⟩
    exact ⟨τ₁ * τ₂, permUnitary_mul τ₁ τ₂⟩
  have hSWAP := isAddressable_gateSWAP_of_gateCNOT hP hCNOT
  rw [← quditSWAP_zmod2] at hSWAP
  exact hn₀ n hn B hSWAP

/-! ### 3. Corollary `coro style`, bullet 1: `SWAP` for rate `> 1/3` -/

/-- **Corollary `coro style`, bullet 1** (`main.tex:953-966`):
On any family of qudit CSS codes `Q n` of minimum distance `≥ 3` and asymptotic rate
`codeRate (Q n) ≥ 1/3 + ε` (`ε > 0`), `quditSWAP F` is eventually not
`permUnitarySet`-addressable. -/
theorem not_permAddressable_swap_of_rate_gt_one_third {F : Type*}
    [Field F] [Fintype F] [DecidableEq F]
    {mX mZ : ℕ → Type*} [∀ n, Fintype (mX n)] [∀ n, Fintype (mZ n)]
    (Q : ∀ n : ℕ, CSSCode F (mX n) (mZ n) (Fin n))
    {ε : ℝ} (hε : 0 < ε) (n₁ : ℕ)
    (hd : ∀ n ≥ n₁, 3 ≤ (Q n).minDistance)
    (hrate : ∀ n ≥ n₁, (1 / 3 : ℝ) + ε ≤ codeRate (Q n)) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ B : CSSLogicalBasis (Q n),
      ¬ IsAddressable B (permUnitarySet F (Fin n)) (quditSWAP F) := by
  refine not_permAddressable_swap_of_rate_sum_gt_one Q (by linarith : 0 < (3 / 2 : ℝ) * ε)
    (max n₁ 1) (fun n hn ↦ hd n (le_trans (le_max_left _ _) hn)) ?_
  intro n hn
  have hn1 : n₁ ≤ n := le_trans (le_max_left _ _) hn
  have : Nonempty (Fin n) := ⟨⟨0, le_trans (le_max_right _ _) hn⟩⟩
  have hsum := css_codeRate_eq_add_sub_one (Q n)
  have hr := hrate n hn1
  have hmin_le : min (classicalCodeRate (Q n).xCode) (classicalCodeRate (Q n).zCode) ≤
      max (classicalCodeRate (Q n).xCode) (classicalCodeRate (Q n).zCode) := min_le_max
  linarith

/-! ### 4. Corollary `coro style`, bullet 3: `CNOT` generates `GL_k(2)` -/

/-- The basis-permutation unitary `|x⟩ ↦ |M x⟩` associated to an invertible binary matrix
`M ∈ GL (Fin k) (ZMod 2)`. -/
noncomputable def linearBasisUnitary {k : ℕ} (M : GL (Fin k) (ZMod 2)) :
    UnitaryOp (ZMod 2) (Fin k) where
  toLinearEquiv :=
    { toFun := fun ψ ↦ WithLp.toLp 2 (fun y : Fin k → ZMod 2 ↦ ψ.ofLp (M⁻¹.val.mulVec y))
      invFun := fun ψ ↦ WithLp.toLp 2 (fun y : Fin k → ZMod 2 ↦ ψ.ofLp (M.val.mulVec y))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun ψ ↦ by
        ext y; change ψ.ofLp (M⁻¹.val.mulVec (M.val.mulVec y)) = ψ.ofLp y
        rw [Matrix.mulVec_mulVec]
        have h : M⁻¹.val * M.val = 1 := by exact_mod_cast M.inv_mul
        rw [h, Matrix.one_mulVec]
      right_inv := fun ψ ↦ by
        ext y; change ψ.ofLp (M.val.mulVec (M⁻¹.val.mulVec y)) = ψ.ofLp y
        rw [Matrix.mulVec_mulVec]
        have h : M.val * M⁻¹.val = 1 := by exact_mod_cast M.mul_inv
        rw [h, Matrix.one_mulVec] }
  norm_map' := fun ψ ↦ by
    let e : (Fin k → ZMod 2) ≃ (Fin k → ZMod 2) :=
      { toFun := fun y ↦ M⁻¹.val.mulVec y
        invFun := fun y ↦ M.val.mulVec y
        left_inv := fun y ↦ by
          dsimp only
          rw [Matrix.mulVec_mulVec]
          have h : M.val * M⁻¹.val = 1 := by exact_mod_cast M.mul_inv
          rw [h, Matrix.one_mulVec]
        right_inv := fun y ↦ by
          dsimp only
          rw [Matrix.mulVec_mulVec]
          have h : M⁻¹.val * M.val = 1 := by exact_mod_cast M.inv_mul
          rw [h, Matrix.one_mulVec] }
    change ‖WithLp.toLp 2 (fun y ↦ ψ.ofLp (e y))‖ = ‖ψ‖
    have hsq : ‖WithLp.toLp 2 (fun y ↦ ψ.ofLp (e y))‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      exact Equiv.sum_comp e (fun y ↦ ‖ψ.ofLp y‖ ^ 2)
    nlinarith [norm_nonneg (WithLp.toLp 2 (fun y ↦ ψ.ofLp (e y))), norm_nonneg ψ]

theorem linearBasisUnitary_apply {k : ℕ} (M : GL (Fin k) (ZMod 2))
    (ψ : QuditSpace (ZMod 2) (Fin k)) (y : Fin k → ZMod 2) :
    (linearBasisUnitary M ψ).ofLp y = ψ.ofLp (M⁻¹.val.mulVec y) := by rfl

theorem linearBasisUnitary_one {k : ℕ} :
    linearBasisUnitary (1 : GL (Fin k) (ZMod 2)) = LinearIsometryEquiv.refl ℂ _ := by
  ext ψ y
  rw [linearBasisUnitary_apply]
  have h1 : ((1 : GL (Fin k) (ZMod 2))⁻¹).val = 1 := by simp
  rw [h1, Matrix.one_mulVec]; rfl

theorem linearBasisUnitary_mul {k : ℕ} (M₁ M₂ : GL (Fin k) (ZMod 2)) :
    linearBasisUnitary (M₁ * M₂) =
      compUnitary (linearBasisUnitary M₁) (linearBasisUnitary M₂) := by
  ext ψ y
  simp only [compUnitary_apply, linearBasisUnitary_apply, Matrix.mulVec_mulVec]
  refine congrArg ψ.ofLp ?_
  have h : (M₁ * M₂)⁻¹.val = M₂⁻¹.val * M₁⁻¹.val := by
    rw [mul_inv_rev]; rfl
  rw [h]

/-- Distinct invertible binary matrices yield non-collinear basis-permutation unitaries. -/
theorem linearBasisUnitary_nonCollinear {k : ℕ} {M₁ M₂ : GL (Fin k) (ZMod 2)} (hne : M₁ ≠ M₂)
    (c : ℂ) (hc : ‖c‖ = 1) :
    linearBasisUnitary M₁ ≠ smulUnitary c hc (linearBasisUnitary M₂) := by
  intro heq
  have hex : ∃ x : Fin k → ZMod 2, M₁.val.mulVec x ≠ M₂.val.mulVec x := by
    by_contra hall; push Not at hall
    apply hne; apply Units.ext; ext i j
    have h := congrFun (hall (Pi.single j 1)) i
    simpa [Matrix.mulVec_single] using h
  obtain ⟨x, hx⟩ := hex
  let y : Fin k → ZMod 2 := M₁.val.mulVec x
  have hval := congrArg (fun (U : UnitaryOp (ZMod 2) (Fin k)) ↦
    (U (EuclideanSpace.single x (1 : ℂ))).ofLp y) heq
  simp only [linearBasisUnitary_apply, smulUnitary_apply, PiLp.smul_apply, smul_eq_mul] at hval
  have h1 : M₁⁻¹.val.mulVec y = x := by
    dsimp [y]; rw [Matrix.mulVec_mulVec]
    have h : M₁⁻¹.val * M₁.val = 1 := by exact_mod_cast M₁.inv_mul
    rw [h, Matrix.one_mulVec]
  have h2 : M₂⁻¹.val.mulVec y ≠ x := by
    intro h
    have := congrArg (M₂.val.mulVec) h
    rw [Matrix.mulVec_mulVec] at this
    have hm : M₂.val * M₂⁻¹.val = 1 := by exact_mod_cast M₂.mul_inv
    rw [hm, Matrix.one_mulVec] at this
    exact hx this
  have heval1 : (EuclideanSpace.single x (1 : ℂ)).ofLp (M₁⁻¹.val.mulVec y) = 1 := by
    rw [h1]; simp [EuclideanSpace.single]
  have heval2 : (EuclideanSpace.single x (1 : ℂ)).ofLp (M₂⁻¹.val.mulVec y) = 0 := by
    rw [EuclideanSpace.single]
    exact @Pi.single_eq_of_ne (Fin k → ZMod 2) (fun _ ↦ ℂ) _ _ x (M₂⁻¹.val.mulVec y) h2 1
  rw [heval1, heval2, mul_zero] at hval
  exact one_ne_zero hval

/-- Placing `gateCNOT` on `t : Fin 2 ↪ Fin k` equals `linearBasisUnitary` for the transvection
adding coordinate `t 0` into coordinate `t 1`. -/
theorem placeUnitary_gateCNOT_eq_transvection {k : ℕ} (t : Fin 2 ↪ Fin k)
    (T : GL (Fin k) (ZMod 2)) (hT : T.val = Matrix.transvection (t 1) (t 0) (1 : ZMod 2)) :
    placeUnitary t gateCNOT = linearBasisUnitary T := by
  have ht_ne : t 1 ≠ t 0 := t.injective.ne (by decide)
  have hT_invol : T.val * T.val = 1 := by
    rw [hT, Matrix.transvection_mul_transvection_same (h := ht_ne),
      CharTwo.add_self_eq_zero, Matrix.transvection_zero]
  have hT_inv : T⁻¹.val = T.val := by
    have h1 : T⁻¹ = T := inv_eq_of_mul_eq_one_right (Units.ext hT_invol)
    exact congrArg Units.val h1
  ext ψ y
  rw [placeUnitary_apply_of_comp t gateCNOT (fun a i ↦ if i = 0 then a 0 else a 1 + a 0)
    gateCNOT_apply, linearBasisUnitary_apply, hT_inv, hT]
  refine congrArg ψ.ofLp ?_
  ext j
  have hmul : (Matrix.transvection (t 1) (t 0) (1 : ZMod 2)).mulVec y j =
      if j = t 1 then y (t 1) + y (t 0) else y j := by
    rw [← Matrix.updateRow_eq_transvection]
    by_cases hj : j = t 1
    · subst hj
      simp [Matrix.mulVec, dotProduct, Matrix.updateRow_self, Matrix.one_apply, add_mul,
        Finset.sum_add_distrib]
    · simp [Matrix.mulVec, dotProduct, Matrix.one_apply, hj]
  rw [hmul]
  by_cases hj1 : j = t 1
  · subst hj1
    simp only [↓reduceIte, mergeTuple_apply_emb, Function.comp_apply,
      Fin.one_eq_zero_iff, Nat.reduceEqDiff]
  · simp only [hj1, ↓reduceIte]
    by_cases hj0 : j = t 0
    · subst hj0
      rw [mergeTuple_apply_emb]; simp
    · have hnot : j ∉ Finset.univ.image t := by
        intro hm; obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
        fin_cases i
        · exact hj0 hi.symm
        · exact hj1 hi.symm
      rw [mergeTuple_apply_not_mem _ _ _ hnot]

/-- Logical `gateCNOT`s generate every invertible binary linear transformation
`linearBasisUnitary M` (`M ∈ GL (Fin k) (ZMod 2)`). -/
theorem exists_logicalAction_linearBasisUnitary_of_gateCNOT {mX mZ ι : Type*}
    [Fintype mX] [Fintype mZ] [Fintype ι] [DecidableEq ι]
    {Q : CSSCode (ZMod 2) mX mZ ι} {B : CSSLogicalBasis Q}
    {P : Set (UnitaryOp (ZMod 2) ι)}
    (hP_one : LinearIsometryEquiv.refl ℂ _ ∈ P)
    (hP_mul : ∀ G₁ ∈ P, ∀ G₂ ∈ P, compUnitary G₁ G₂ ∈ P)
    (hCNOT : IsAddressable B P gateCNOT)
    (M : GL (Fin Q.logicalDim) (ZMod 2)) :
    ∃ G ∈ P, HasLogicalAction B G (linearBasisUnitary M) := by
  let PropM : Matrix (Fin Q.logicalDim) (Fin Q.logicalDim) (ZMod 2) → Prop :=
    fun A ↦ ∀ hA : Matrix.det A ≠ 0,
      ∃ G ∈ P, HasLogicalAction B G
        (linearBasisUnitary (Matrix.nonsingInvUnit A (isUnit_iff_ne_zero.mpr hA)))
  have hMdet : Matrix.det M.val ≠ 0 := by
    have hu : IsUnit (Matrix.det M.val) :=
      (Matrix.isUnit_iff_isUnit_det M.val).mp ⟨M, rfl⟩
    exact hu.ne_zero
  have hmain : PropM M.val := by
    refine Matrix.diagonal_transvection_induction_of_det_ne_zero PropM M.val hMdet ?_ ?_ ?_
    · intro D hD _
      have hD1 : Matrix.diagonal D = 1 := by
        have hprod : ∏ i : Fin Q.logicalDim, D i ≠ 0 := by rwa [Matrix.det_diagonal] at hD
        have hall : ∀ i : Fin Q.logicalDim, D i = 1 := by
          intro i
          have hne : D i ≠ 0 := fun hz ↦ hprod (Finset.prod_eq_zero (Finset.mem_univ i) hz)
          rcases zmod2_cases (D i) with h0 | h1
          · exact absurd h0 hne
          · exact h1
        ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply, hall]
      have hU1 : Matrix.nonsingInvUnit (Matrix.diagonal D) (isUnit_iff_ne_zero.mpr hD) = 1 := by
        apply Units.ext; exact hD1
      rw [hU1, linearBasisUnitary_one]
      exact ⟨LinearIsometryEquiv.refl ℂ _, hP_one, fun _ hψ ↦ hψ, fun _ ↦ rfl⟩
    · intro τ hdet
      rcases zmod2_cases τ.c with hc0 | hc1
      · have hto1 : τ.toMatrix = 1 := by
          cases τ with
          | mk i j hij c =>
            dsimp at hc0; subst hc0
            rw [Matrix.TransvectionStruct.toMatrix_mk, Matrix.transvection_zero]
        have hU1 : Matrix.nonsingInvUnit τ.toMatrix (isUnit_iff_ne_zero.mpr hdet) = 1 := by
          apply Units.ext; exact hto1
        rw [hU1, linearBasisUnitary_one]
        exact ⟨LinearIsometryEquiv.refl ℂ _, hP_one, fun _ hψ ↦ hψ, fun _ ↦ rfl⟩
      · let t : Fin 2 ↪ Fin Q.logicalDim :=
          ⟨fun a ↦ if a = 0 then τ.j else τ.i, by
            intro a b hab
            fin_cases a <;> fin_cases b <;> simp_all [τ.hij, τ.hij.symm]⟩
        obtain ⟨G, hGP, hG⟩ := hCNOT t
        refine ⟨G, hGP, ?_⟩
        have hTval : (Matrix.nonsingInvUnit τ.toMatrix (isUnit_iff_ne_zero.mpr hdet)).val =
            Matrix.transvection (t 1) (t 0) (1 : ZMod 2) := by
          change τ.toMatrix = Matrix.transvection τ.i τ.j 1
          cases τ with
          | mk i j hij c =>
            dsimp at hc1; subst hc1
            exact Matrix.TransvectionStruct.toMatrix_mk i j hij 1
        rw [← placeUnitary_gateCNOT_eq_transvection t _ hTval]
        exact hG
    · intro A B' hA hB' ihA ihB' hAB
      obtain ⟨G₁, hG₁P, hG₁⟩ := ihA hA
      obtain ⟨G₂, hG₂P, hG₂⟩ := ihB' hB'
      refine ⟨compUnitary G₁ G₂, hP_mul G₁ hG₁P G₂ hG₂P, ?_⟩
      have hUeq : Matrix.nonsingInvUnit (A * B') (isUnit_iff_ne_zero.mpr hAB) =
          Matrix.nonsingInvUnit A (isUnit_iff_ne_zero.mpr hA) *
            Matrix.nonsingInvUnit B' (isUnit_iff_ne_zero.mpr hB') := by
        apply Units.ext; rfl
      rw [hUeq, linearBasisUnitary_mul]
      exact hG₁.comp hG₂
  obtain ⟨G, hGP, hG⟩ := hmain hMdet
  have hMeq : Matrix.nonsingInvUnit M.val (isUnit_iff_ne_zero.mpr hMdet) = M := by
    apply Units.ext; rfl
  rw [hMeq] at hG
  exact ⟨G, hGP, hG⟩

/-- **Corollary `coro style`, bullet 3 (sharp version matching Lemma `lem:count-GLn`)**
(`main.tex:960-972`):
On any family of binary CSS codes `Q n` of minimum distance `≥ 3` and rate
`codeRate (Q n) ≥ √(log n / (n * log 2)) + c / √n` (`c > 0`), `gateCNOT` is eventually NOT
`permUnitarySet`-addressable. -/
theorem not_permAddressable_cnot_of_rate_gt_sqrt_log
    {mX mZ : ℕ → Type*} [∀ n, Fintype (mX n)] [∀ n, Fintype (mZ n)]
    (Q : ∀ n : ℕ, CSSCode (ZMod 2) (mX n) (mZ n) (Fin n))
    {c : ℝ} (hc : 0 < c) (n₁ : ℕ)
    (hd : ∀ n ≥ n₁, 3 ≤ (Q n).minDistance)
    (hrate : ∀ n ≥ n₁,
      Real.sqrt (Real.log (n : ℝ) / ((n : ℝ) * Real.log (2 : ℝ))) +
        c / Real.sqrt (n : ℝ) ≤ codeRate (Q n)) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ B : CSSLogicalBasis (Q n),
      ¬ IsAddressable B (permUnitarySet (ZMod 2) (Fin n)) gateCNOT := by
  classical
  let a : ℕ → ℕ := fun n ↦ (Q n).logicalDim
  let b : ℕ → ℕ := fun n ↦
    max (Module.finrank (ZMod 2) (Q n).xCode) (Module.finrank (ZMod 2) (Q n).zCode)
  have hb_le : ∀ n ≥ n₁, b n ≤ n := by
    intro n _
    dsimp [b]
    refine max_le ?_ ?_
    · simpa [Module.finrank_fin_fun] using Submodule.finrank_le (Q n).xCode
    · simpa [Module.finrank_fin_fun] using Submodule.finrank_le (Q n).zCode
  have hrate_ab : ∀ n ≥ n₁,
      Real.sqrt (Real.log (n : ℝ) / ((n : ℝ) * Real.log (Fintype.card (ZMod 2) : ℝ))) +
        c / Real.sqrt (n : ℝ) ≤ (a n : ℝ) / (n : ℝ) := by
    intro n hn
    have hcard2 : (Fintype.card (ZMod 2) : ℝ) = (2 : ℝ) := by norm_num
    rw [hcard2]
    simpa [codeRate_eq_div, a] using hrate n hn
  obtain ⟨n₀, hn₀⟩ := eventually_factorial_div_lt_pow_and_card_GL (ZMod 2) hc n₁ hb_le hrate_ab
  refine ⟨max n₀ n₁, fun n hn B hCNOT ↦ ?_⟩
  have hn0 : n₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : n₁ ≤ n := le_trans (le_max_right _ _) hn
  have hP_one : LinearIsometryEquiv.refl ℂ _ ∈ permUnitarySet (ZMod 2) (Fin n) :=
    ⟨1, permUnitary_one⟩
  have hP_mul : ∀ G₁ ∈ permUnitarySet (ZMod 2) (Fin n), ∀ G₂ ∈ permUnitarySet (ZMod 2) (Fin n),
      compUnitary G₁ G₂ ∈ permUnitarySet (ZMod 2) (Fin n) := by
    rintro _ ⟨τ₁, rfl⟩ _ ⟨τ₂, rfl⟩
    exact ⟨τ₁ * τ₂, permUnitary_mul τ₁ τ₂⟩
  let S : Finset (UnitaryOp (ZMod 2) (Fin (Q n).logicalDim)) :=
    Finset.univ.image (fun M : GL (Fin (Q n).logicalDim) (ZMod 2) ↦ linearBasisUnitary M)
  have hcardS : S.card = Nat.card (GL (Fin (Q n).logicalDim) (ZMod 2)) := by
    rw [Finset.card_image_of_injective]
    · rw [Finset.card_univ, Nat.card_eq_fintype_card]
    · intro M₁ M₂ heq
      by_contra hne
      have h1 : smulUnitary (1 : ℂ) norm_one (linearBasisUnitary M₂) = linearBasisUnitary M₂ := by
        ext ψ y; simp
      exact linearBasisUnitary_nonCollinear hne 1 norm_one (heq.trans h1.symm)
  have hnoncol : ∀ U ∈ S, ∀ V ∈ S, U ≠ V → ∀ (μ : ℂ) (hμ : ‖μ‖ = 1), U ≠ smulUnitary μ hμ V := by
    intro U hU V hV hne μ hμ
    obtain ⟨M₁, _, rfl⟩ := Finset.mem_image.mp hU
    obtain ⟨M₂, _, rfl⟩ := Finset.mem_image.mp hV
    exact linearBasisUnitary_nonCollinear (fun h ↦ hne (congrArg linearBasisUnitary h)) μ hμ
  have himpl : ∀ U ∈ S, ∃ τ : Equiv.Perm (Fin n),
      HasLogicalActionUpToPhase B (permUnitary (ZMod 2) τ) U := by
    intro U hU
    obtain ⟨M, _, rfl⟩ := Finset.mem_image.mp hU
    obtain ⟨G, ⟨τ, rfl⟩, hG⟩ :=
      exists_logicalAction_linearBasisUnitary_of_gateCNOT hP_one hP_mul hCNOT M
    exact ⟨τ, hG.toUpToPhase⟩
  have hle := card_basis_nonCollinear_perm_le (hd n hn1) B S hnoncol himpl
  rw [hcardS, Fintype.card_fin] at hle
  have hlt := (hn₀ n hn0).2
  exact not_lt_of_ge hle hlt

end

end Papers.arxiv_2502_13889
