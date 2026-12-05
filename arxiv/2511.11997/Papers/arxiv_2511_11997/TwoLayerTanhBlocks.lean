module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Paulo Henrique Foganholo Biazetto,
Mirko Fiacchini, Christophe Prieur, and Gustavo Artur de Andrade, "Imitation Learning with
Safety and L2 Stability Certificates for Boundary Control of Reaction-Diffusion PDEs",
arXiv:2511.11997 (v1), https://arxiv.org/abs/2511.11997. Original paper copyright (c) 2025
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode,
Section 5). Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2511.11997/README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2511_11997.LyapunovStability
public import Papers.arxiv_2511_11997.SectorLoopTransform

import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Layer 10-Neuron `tanh` Controller Architecture and Loop-Transformed Block Bounds

Defines the 2-layer, 10-neuron-per-layer zero-bias `tanh` controller `twoLayerTanhController` from
Section 5 of Biazetto, Fiacchini, Prieur, and de Andrade (`arXiv:2511.11997v1`), proves nonzero
layer weights, exact pre-activation intervals, and tight $O(\varepsilon^2)$ / $O(\varepsilon)$
perturbation bounds for its loop-transformed normalized block `tanhNormalizedBlock (-zMax) zMax`.

## Main declarations

- `twoLayerTanhController`, `twoLayerTanhController_W_zero_ne_zero`,
  `twoLayerTanhController_W_one_ne_zero`, `twoLayerTanhController_WOut_ne_zero`: 2-layer,
  10-neuron-per-layer zero-bias `tanh` `FeedforwardController n₀ 1 2` realizing gain $K$ at scale
  $\varepsilon$.
- `twoLayerTanhController_tildeN_bounds`: exact perturbation bounds on `tildeNuz - K`, `tildeNux`,
  `tildeNvz`, and `tildeNvx` for `twoLayerTanhController K ε` over `hypercubeSet (-zMax) zMax`.
-/

public section

namespace Papers.arxiv_2511_11997

open scoped Matrix

/-! ### 1. Two-layer 10-neuron `tanh` architecture and isolated block entries -/

/-- Zero-bias 2-layer, 10-neuron-per-layer `tanh` `FeedforwardController n₀ 1 2` scaling input
weights by $\varepsilon$ and output weights by $1 / \varepsilon$ to realize linear gain $K$ as
$\varepsilon \to 0^+$. -/
noncomputable def twoLayerTanhController {n₀ : ℕ} (K : Matrix (Fin 1) (Fin n₀) ℝ) (ε : ℝ) :
    FeedforwardController n₀ 1 2 where
  hiddenWidth := ![10, 10]
  W := Fin.cases
    (Matrix.of fun (r : Fin 10) (c : Fin n₀) ↦ if r.val = c.val then ε else 0)
    (Fin.cases
      (Matrix.of fun (r : Fin 10) (c : Fin 10) ↦ if r.val < n₀ ∧ r.val = c.val then 1 else 0)
      (fun i ↦ Fin.elim0 i))
  b := fun _ ↦ 0
  WOut := Matrix.of fun (r : Fin 1) (c : Fin 10) ↦
    if hc : c.val < n₀ then (1 / ε) * K r ⟨c.val, hc⟩ else 0
  bOut := 0
  φ := Real.tanh

@[simp, grind =]
theorem twoLayerTanhController_hiddenWidth {n₀ : ℕ} (K : Matrix (Fin 1) (Fin n₀) ℝ) (ε : ℝ) :
    (twoLayerTanhController K ε).hiddenWidth = ![10, 10] := by rfl

@[simp, grind =]
theorem twoLayerTanhController_totalNeurons {n₀ : ℕ} (K : Matrix (Fin 1) (Fin n₀) ℝ) (ε : ℝ) :
    (twoLayerTanhController K ε).totalNeurons = 20 := by
  rw [FeedforwardController.totalNeurons_def, Fin.sum_univ_two]
  rfl

@[simp, grind =]
theorem twoLayerTanhController_φ {n₀ : ℕ} (K : Matrix (Fin 1) (Fin n₀) ℝ) (ε : ℝ) :
    (twoLayerTanhController K ε).φ = Real.tanh := by rfl

@[simp, grind =]
theorem twoLayerTanhController_b {n₀ : ℕ} (K : Matrix (Fin 1) (Fin n₀) ℝ) (ε : ℝ) (i : Fin 2) :
    (twoLayerTanhController K ε).b i = 0 := by rfl

@[simp, grind =]
theorem twoLayerTanhController_bOut {n₀ : ℕ} (K : Matrix (Fin 1) (Fin n₀) ℝ) (ε : ℝ) :
    (twoLayerTanhController K ε).bOut = 0 := by rfl

/-- When $n_0 \ge 1$ and $\varepsilon \ne 0$, layer 1 weights `W 0` are nonzero. -/
theorem twoLayerTanhController_W_zero_ne_zero {n₀ : ℕ} (hn₀ : 1 ≤ n₀)
    (K : Matrix (Fin 1) (Fin n₀) ℝ) {ε : ℝ} (hε : ε ≠ 0) :
    (twoLayerTanhController K ε).W 0 ≠ 0 := by
  intro h
  have h10 : (0 : ℕ) < (twoLayerTanhController K ε).hiddenWidth 0 := by
    rw [twoLayerTanhController_hiddenWidth]; norm_num
  have hent := congrFun (congrFun h ⟨0, h10⟩) ⟨0, hn₀⟩
  change ε = 0 at hent
  exact hε hent

/-- When $n_0 \ge 1$, layer 2 weights `W 1` are nonzero. -/
theorem twoLayerTanhController_W_one_ne_zero {n₀ : ℕ} (hn₀ : 1 ≤ n₀)
    (K : Matrix (Fin 1) (Fin n₀) ℝ) (ε : ℝ) :
    (twoLayerTanhController K ε).W 1 ≠ 0 := by
  intro h
  have h10_1 : (0 : ℕ) < (twoLayerTanhController K ε).hiddenWidth 1 := by
    rw [twoLayerTanhController_hiddenWidth]; norm_num
  have h10_0 :
      (0 : ℕ) < Fin.cases n₀ (twoLayerTanhController K ε).hiddenWidth (Fin.castSucc 1) := by
    change (0 : ℕ) < (twoLayerTanhController K ε).hiddenWidth 0
    rw [twoLayerTanhController_hiddenWidth]; norm_num
  have hent := congrFun (congrFun h ⟨0, h10_1⟩) ⟨0, h10_0⟩
  change (if (0 : ℕ) < n₀ ∧ (0 : ℕ) = 0 then (1 : ℝ) else 0) = 0 at hent
  rw [ite_eq_left ⟨hn₀, rfl⟩] at hent
  norm_num at hent

/-- When $K \ne 0$, $n_0 \le 10$, and $\varepsilon \ne 0$, output weights `WOut` are nonzero. -/
theorem twoLayerTanhController_WOut_ne_zero {n₀ : ℕ} (hn₀ : n₀ ≤ 10)
    {K : Matrix (Fin 1) (Fin n₀) ℝ} (hK : K ≠ 0) {ε : ℝ} (hε : ε ≠ 0) :
    (twoLayerTanhController K ε).WOut ≠ 0 := by
  intro h
  apply hK
  ext r c
  have hlt : c.val < 10 := Nat.lt_of_lt_of_le c.isLt hn₀
  have hent := congrFun (congrFun h r) ⟨c.val, hlt⟩
  change (if hc : c.val < n₀ then (1 / ε) * K r ⟨c.val, hc⟩ else 0) = 0 at hent
  rw [dite_eq_left_of_eq_true (eq_true c.isLt), mul_eq_zero, one_div, inv_eq_zero] at hent
  exact hent.resolve_left hε

private lemma symm_of_lt_ten {n₀ : ℕ} {K : Matrix (Fin 1) (Fin n₀) ℝ} {ε : ℝ}
    (idx : Fin (twoLayerTanhController K ε).totalNeurons) (h : idx.val < 10) :
    (finSigmaFinEquiv (n := (twoLayerTanhController K ε).hiddenWidth)).symm idx =
      ⟨0, ⟨idx.val, h⟩⟩ := by
  apply (finSigmaFinEquiv (n := (twoLayerTanhController K ε).hiddenWidth)).injective
  erw [Equiv.apply_symm_apply]
  ext
  simp [finSigmaFinEquiv_apply]

private lemma symm_of_ge_ten {n₀ : ℕ} {K : Matrix (Fin 1) (Fin n₀) ℝ} {ε : ℝ}
    (idx : Fin (twoLayerTanhController K ε).totalNeurons) (h : 10 ≤ idx.val) :
    (finSigmaFinEquiv (n := (twoLayerTanhController K ε).hiddenWidth)).symm idx =
      ⟨1, ⟨idx.val - 10, by
        have hw1 : (twoLayerTanhController K ε).hiddenWidth 1 = 10 := by
          rw [twoLayerTanhController_hiddenWidth]; rfl
        have h20 := idx.isLt.trans_eq (twoLayerTanhController_totalNeurons K ε)
        rw [hw1]; omega⟩⟩ := by
  apply (finSigmaFinEquiv (n := (twoLayerTanhController K ε).hiddenWidth)).injective
  erw [Equiv.apply_symm_apply]
  ext
  simp only [finSigmaFinEquiv_apply]
  have h10 : (∑ x : Fin (1 : Fin 2).val,
      (twoLayerTanhController K ε).hiddenWidth (Fin.castLE (by omega) x)) = 10 := by
    simp [twoLayerTanhController_hiddenWidth]
  rw [h10]
  omega

private lemma eval_toIsolated_Nvz_of_eq {n₀ nᵤ ℓ : ℕ} (nn : FeedforwardController n₀ nᵤ ℓ)
    {p : (i : Fin ℓ) × Fin (nn.hiddenWidth i)} {i0 : Fin ℓ} (hi0 : i0.castSucc = 0)
    (j : Fin (nn.hiddenWidth i0)) (hp : p = ⟨i0, j⟩) (c : Fin n₀) :
    (if h : p.1.castSucc = 0 then nn.W p.1 p.2 (Fin.cast (by rw [h]; rfl) c) else 0) =
      nn.W i0 j (Fin.cast (by rw [hi0]; rfl) c) := by
  subst hp
  rw [dite_eq_left_of_eq_true (eq_true hi0)]

private lemma eval_toIsolated_Nvw_of_eq {n₀ nᵤ ℓ : ℕ} (nn : FeedforwardController n₀ nᵤ ℓ)
    {p q : (i : Fin ℓ) × Fin (nn.hiddenWidth i)}
    {i1 i0 : Fin ℓ} (hi : i1.castSucc = i0.succ)
    (j1 : Fin (nn.hiddenWidth i1)) (j0 : Fin (nn.hiddenWidth i0))
    (hp : p = ⟨i1, j1⟩) (hq : q = ⟨i0, j0⟩) :
    (if h : p.1.castSucc = q.1.succ then nn.W p.1 p.2 (Fin.cast (by rw [h]; rfl) q.2) else 0) =
      nn.W i1 j1 (Fin.cast (by rw [hi]; rfl) j0) := by
  subst hp; subst hq
  rw [dite_eq_left_of_eq_true (eq_true hi)]

private lemma eval_toIsolated_Nuw_of_eq {n₀ nᵤ ℓ : ℕ} (nn : FeedforwardController n₀ nᵤ ℓ)
    {q : (i : Fin ℓ) × Fin (nn.hiddenWidth i)}
    {i0 : Fin ℓ} (hi : i0.succ = Fin.last ℓ) (j0 : Fin (nn.hiddenWidth i0))
    (hq : q = ⟨i0, j0⟩) (r : Fin nᵤ) :
    (if h : q.1.succ = Fin.last ℓ then nn.WOut r (Fin.cast (by rw [← h]; rfl) q.2) else 0) =
      nn.WOut r (Fin.cast (by rw [← hi]; rfl) j0) := by
  subst hq
  rw [dite_eq_left_of_eq_true (eq_true hi)]

private lemma twoLayer_Nvz_apply {n₀ : ℕ} (hn₀ : n₀ ≤ 10) (K : Matrix (Fin 1) (Fin n₀) ℝ)
    (ε : ℝ) (row : Fin (twoLayerTanhController K ε).totalNeurons) (c : Fin n₀) :
    (twoLayerTanhController K ε).toIsolated.Nvz row c = if row.val = c.val then ε else 0 := by
  rw [FeedforwardController.toIsolated_Nvz_apply]
  dsimp only
  by_cases hlt : row.val < 10
  · have hp := symm_of_lt_ten row hlt
    rw [eval_toIsolated_Nvz_of_eq (twoLayerTanhController K ε) (i0 := 0) rfl ⟨row.val, hlt⟩ hp c]
    rfl
  · have hp := symm_of_ge_ten row (not_lt.mp hlt)
    have h1 : ((finSigmaFinEquiv (n := (twoLayerTanhController K ε).hiddenWidth)).symm
        row).1.castSucc ≠ 0 := by
      rw [hp]; exact (by decide : (1 : Fin 2).castSucc ≠ 0)
    have hne : row.val ≠ c.val := by have := c.isLt; omega
    rw [dite_eq_right_of_eq_false (eq_false h1), ite_eq_right_iff.mpr fun h ↦ absurd h hne]

private lemma twoLayer_Nvw_apply {n₀ : ℕ} (K : Matrix (Fin 1) (Fin n₀) ℝ) (ε : ℝ)
    (row col : Fin (twoLayerTanhController K ε).totalNeurons) :
    (twoLayerTanhController K ε).toIsolated.Nvw row col =
      if col.val < n₀ ∧ row.val = 10 + col.val then 1 else 0 := by
  rw [FeedforwardController.toIsolated_Nvw_apply]
  dsimp only
  have hrow_lt : row.val < 20 := row.isLt.trans_eq (twoLayerTanhController_totalNeurons K ε)
  by_cases hr : row.val < 10
  · have hp := symm_of_lt_ten row hr
    have hne : ((finSigmaFinEquiv (n := (twoLayerTanhController K ε).hiddenWidth)).symm
        row).1.castSucc ≠
        ((finSigmaFinEquiv (n := (twoLayerTanhController K ε).hiddenWidth)).symm
          col).1.succ := by
      rw [hp]; dsimp only
      change (0 : Fin 3) ≠ _; exact (Fin.succ_ne_zero _).symm
    rw [dite_eq_right_of_eq_false (eq_false hne)]
    symm; exact ite_eq_right_iff.mpr fun ⟨_, heq⟩ ↦ by omega
  · have hrge : 10 ≤ row.val := not_lt.mp hr
    have hp := symm_of_ge_ten row hrge
    by_cases hc : col.val < 10
    · have hq := symm_of_lt_ten col hc
      rw [eval_toIsolated_Nvw_of_eq (twoLayerTanhController K ε) (i1 := 1) (i0 := 0) rfl
        ⟨row.val - 10, _⟩ ⟨col.val, hc⟩ hp hq]
      change (if row.val - 10 < n₀ ∧ row.val - 10 = col.val then (1 : ℝ) else 0) = _
      by_cases h1 : col.val < n₀ ∧ row.val = 10 + col.val
      · have h2 : row.val - 10 < n₀ ∧ row.val - 10 = col.val := by omega
        rw [ite_eq_left_iff.mpr fun h ↦ absurd h2 h, ite_eq_left_iff.mpr fun h ↦ absurd h1 h]
      · have h2 : ¬(row.val - 10 < n₀ ∧ row.val - 10 = col.val) := by omega
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2, ite_eq_right_iff.mpr fun h ↦ absurd h h1]
    · have hq := symm_of_ge_ten col (not_lt.mp hc)
      have hne : ((finSigmaFinEquiv (n := (twoLayerTanhController K ε).hiddenWidth)).symm
          row).1.castSucc ≠
          ((finSigmaFinEquiv (n := (twoLayerTanhController K ε).hiddenWidth)).symm
            col).1.succ := by
        rw [hp, hq]; exact (by decide : (1 : Fin 2).castSucc ≠ (1 : Fin 2).succ)
      rw [dite_eq_right_of_eq_false (eq_false hne)]
      symm; exact ite_eq_right_iff.mpr fun ⟨_, heq⟩ ↦ by omega

private lemma twoLayer_Nuw_apply {n₀ : ℕ} (K : Matrix (Fin 1) (Fin n₀) ℝ) (ε : ℝ)
    (r : Fin 1) (col : Fin (twoLayerTanhController K ε).totalNeurons) :
    (twoLayerTanhController K ε).toIsolated.Nuw r col =
      if hc : 10 ≤ col.val ∧ col.val - 10 < n₀ then (1 / ε) * K r ⟨col.val - 10, hc.2⟩ else 0 := by
  rw [FeedforwardController.toIsolated_Nuw_apply]
  dsimp only
  by_cases hc : col.val < 10
  · have hq := symm_of_lt_ten col hc
    have h0 : ((finSigmaFinEquiv (n := (twoLayerTanhController K ε).hiddenWidth)).symm
        col).1.succ ≠ Fin.last 2 := by
      rw [hq]; exact (by decide : (0 : Fin 2).succ ≠ Fin.last 2)
    have hfalse : ¬(10 ≤ col.val ∧ col.val - 10 < n₀) := by omega
    rw [dite_eq_right_of_eq_false (eq_false h0), dite_eq_right_of_eq_false (eq_false hfalse)]
  · have hge : 10 ≤ col.val := not_lt.mp hc
    have hq := symm_of_ge_ten col hge
    rw [eval_toIsolated_Nuw_of_eq (twoLayerTanhController K ε) (i0 := 1) rfl
      ⟨col.val - 10, _⟩ hq r]
    change (if hlt : col.val - 10 < n₀ then (1 / ε) * K r ⟨col.val - 10, hlt⟩ else 0) = _
    by_cases hlt : col.val - 10 < n₀
    · have hand : 10 ≤ col.val ∧ col.val - 10 < n₀ := ⟨hge, hlt⟩
      rw [dite_eq_left_of_eq_true (eq_true hlt), dite_eq_left_of_eq_true (eq_true hand)]
    · have hn : ¬(10 ≤ col.val ∧ col.val - 10 < n₀) := fun h ↦ hlt h.2
      rw [dite_eq_right_of_eq_false (eq_false hlt), dite_eq_right_of_eq_false (eq_false hn)]

private lemma twoLayer_Nvw_mul_diag_sq_eq_zero {n₀ : ℕ} (K : Matrix (Fin 1) (Fin n₀) ℝ) (ε : ℝ)
    (d : Fin (twoLayerTanhController K ε).totalNeurons → ℝ) :
    ((twoLayerTanhController K ε).toIsolated.Nvw * Matrix.diagonal d) ^ 2 = 0 := by
  ext row col
  rw [sq, Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun mid _ ↦ ?_
  rw [Matrix.mul_diagonal, Matrix.mul_diagonal, twoLayer_Nvw_apply, twoLayer_Nvw_apply]
  by_cases h1 : mid.val < n₀ ∧ row.val = 10 + mid.val
  · have h2 : ¬(col.val < n₀ ∧ mid.val = 10 + col.val) := by
      have h20 := row.isLt.trans_eq (twoLayerTanhController_totalNeurons K ε); omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2, zero_mul, mul_zero]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, zero_mul, zero_mul]

private lemma inv_one_sub_of_sq_eq_zero {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hsq : M ^ 2 = 0) : (1 - M)⁻¹ = 1 + M := by
  have hmul : (1 - M) * (1 + M) = 1 := by
    calc (1 - M) * (1 + M) = 1 - M ^ 2 := by noncomm_ring
      _ = 1 := by rw [hsq, sub_zero]
  exact Matrix.inv_eq_right_inv hmul

/-! ### 2. Pre-activation bounds and loop-transformed blocks for `twoLayerTanhController` -/

private lemma twoLayer_preActInterval_fst_lt_n0 {n₀ : ℕ} (hn₀ : n₀ ≤ 10)
    (K : Matrix (Fin 1) (Fin n₀) ℝ) {ε : ℝ} (hε : 0 < ε)
    {zMax : Fin n₀ → ℝ} (hzMax : ∀ i, 0 ≤ zMax i)
    (row : Fin (twoLayerTanhController K ε).totalNeurons) (hrow : row.val < n₀) :
    (twoLayerTanhController K ε).toIsolated.preActInterval (-zMax) zMax row =
      (-(ε * zMax ⟨row.val, hrow⟩), ε * zMax ⟨row.val, hrow⟩) := by
  rw [IsolatedController.preActInterval_def]
  have hvb : (twoLayerTanhController K ε).toIsolated.Nvb row = 0 := by
    rw [((twoLayerTanhController K ε).toIsolated_zero_biases
      (twoLayerTanhController_b K ε) (twoLayerTanhController_bOut K ε)).2]; rfl
  have hlt10 : row.val < 10 := Nat.lt_of_lt_of_le hrow hn₀
  have hloW : (∑ j : Fin row.1, min
      ((twoLayerTanhController K ε).toIsolated.Nvw row ⟨j.1, j.2.trans row.2⟩ *
        (twoLayerTanhController K ε).toIsolated.φ
          ((twoLayerTanhController K ε).toIsolated.preActInterval (-zMax) zMax
            ⟨j.1, j.2.trans row.2⟩).1)
      ((twoLayerTanhController K ε).toIsolated.Nvw row ⟨j.1, j.2.trans row.2⟩ *
        (twoLayerTanhController K ε).toIsolated.φ
          ((twoLayerTanhController K ε).toIsolated.preActInterval (-zMax) zMax
            ⟨j.1, j.2.trans row.2⟩).2)) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      rw [twoLayer_Nvw_apply, ite_eq_right_iff.mpr fun h ↦ by omega]; simp
  have hhiW : (∑ j : Fin row.1, max
      ((twoLayerTanhController K ε).toIsolated.Nvw row ⟨j.1, j.2.trans row.2⟩ *
        (twoLayerTanhController K ε).toIsolated.φ
          ((twoLayerTanhController K ε).toIsolated.preActInterval (-zMax) zMax
            ⟨j.1, j.2.trans row.2⟩).1)
      ((twoLayerTanhController K ε).toIsolated.Nvw row ⟨j.1, j.2.trans row.2⟩ *
        (twoLayerTanhController K ε).toIsolated.φ
          ((twoLayerTanhController K ε).toIsolated.preActInterval (-zMax) zMax
            ⟨j.1, j.2.trans row.2⟩).2)) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      rw [twoLayer_Nvw_apply, ite_eq_right_iff.mpr fun h ↦ by omega]; simp
  let k₀ : Fin n₀ := ⟨row.val, hrow⟩
  have hloZ : (∑ k : Fin n₀, min ((twoLayerTanhController K ε).toIsolated.Nvz row k * (-zMax) k)
      ((twoLayerTanhController K ε).toIsolated.Nvz row k * zMax k)) = -(ε * zMax k₀) := by
    rw [Finset.sum_eq_single k₀]
    · rw [twoLayer_Nvz_apply hn₀, ite_eq_left rfl, Pi.neg_apply, mul_neg]
      exact min_eq_left (by nlinarith [hzMax k₀])
    · intro k _ hne
      rw [twoLayer_Nvz_apply hn₀, ite_eq_right (fun h ↦ hne (Fin.ext h.symm))]
      simp
    · exact fun h ↦ absurd (Finset.mem_univ k₀) h
  have hhiZ : (∑ k : Fin n₀, max ((twoLayerTanhController K ε).toIsolated.Nvz row k * (-zMax) k)
      ((twoLayerTanhController K ε).toIsolated.Nvz row k * zMax k)) = ε * zMax k₀ := by
    rw [Finset.sum_eq_single k₀]
    · rw [twoLayer_Nvz_apply hn₀, ite_eq_left rfl, Pi.neg_apply, mul_neg]
      exact max_eq_right (by nlinarith [hzMax k₀])
    · intro k _ hne
      rw [twoLayer_Nvz_apply hn₀, ite_eq_right (fun h ↦ hne (Fin.ext h.symm))]
      simp
    · exact fun h ↦ absurd (Finset.mem_univ k₀) h
  rw [hloZ, hhiZ, hloW, hhiW, hvb]
  ext <;> simp [k₀]

private lemma twoLayer_preActInterval_snd_lt_n0 {n₀ : ℕ} (hn₀ : n₀ ≤ 10)
    (K : Matrix (Fin 1) (Fin n₀) ℝ) {ε : ℝ} (hε : 0 < ε)
    {zMax : Fin n₀ → ℝ} (hzMax : ∀ i, 0 ≤ zMax i)
    (row : Fin (twoLayerTanhController K ε).totalNeurons)
    (h10 : 10 ≤ row.val) (hsub : row.val - 10 < n₀) :
    (twoLayerTanhController K ε).toIsolated.preActInterval (-zMax) zMax row =
      (-Real.tanh (ε * zMax ⟨row.val - 10, hsub⟩),
        Real.tanh (ε * zMax ⟨row.val - 10, hsub⟩)) := by
  rw [IsolatedController.preActInterval_def]
  have hφ_eq : (twoLayerTanhController K ε).toIsolated.φ = Real.tanh := by
    rw [FeedforwardController.toIsolated_φ, twoLayerTanhController_φ]
  have hvb : (twoLayerTanhController K ε).toIsolated.Nvb row = 0 := by
    rw [((twoLayerTanhController K ε).toIsolated_zero_biases
      (twoLayerTanhController_b K ε) (twoLayerTanhController_bOut K ε)).2]; rfl
  have hloZ : (∑ k : Fin n₀, min ((twoLayerTanhController K ε).toIsolated.Nvz row k * (-zMax) k)
      ((twoLayerTanhController K ε).toIsolated.Nvz row k * zMax k)) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by
      rw [twoLayer_Nvz_apply hn₀, ite_eq_right (by have := k.isLt; omega)]; simp
  have hhiZ : (∑ k : Fin n₀, max ((twoLayerTanhController K ε).toIsolated.Nvz row k * (-zMax) k)
      ((twoLayerTanhController K ε).toIsolated.Nvz row k * zMax k)) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by
      rw [twoLayer_Nvz_apply hn₀, ite_eq_right (by have := k.isLt; omega)]; simp
  let j₀ : Fin row.1 := ⟨row.val - 10, by omega⟩
  let j₀' : Fin (twoLayerTanhController K ε).totalNeurons := ⟨j₀.1, j₀.2.trans row.2⟩
  have hj₀_int :
      (twoLayerTanhController K ε).toIsolated.preActInterval (-zMax) zMax j₀' =
        (-(ε * zMax ⟨row.val - 10, hsub⟩), ε * zMax ⟨row.val - 10, hsub⟩) :=
    twoLayer_preActInterval_fst_lt_n0 hn₀ K hε hzMax j₀' hsub
  have hloW : (∑ j : Fin row.1, min
      ((twoLayerTanhController K ε).toIsolated.Nvw row ⟨j.1, j.2.trans row.2⟩ *
        (twoLayerTanhController K ε).toIsolated.φ
          ((twoLayerTanhController K ε).toIsolated.preActInterval (-zMax) zMax
            ⟨j.1, j.2.trans row.2⟩).1)
      ((twoLayerTanhController K ε).toIsolated.Nvw row ⟨j.1, j.2.trans row.2⟩ *
        (twoLayerTanhController K ε).toIsolated.φ
          ((twoLayerTanhController K ε).toIsolated.preActInterval (-zMax) zMax
            ⟨j.1, j.2.trans row.2⟩).2)) =
      -Real.tanh (ε * zMax ⟨row.val - 10, hsub⟩) := by
    rw [Finset.sum_eq_single j₀]
    · rw [twoLayer_Nvw_apply, ite_eq_left ⟨hsub, by dsimp [j₀]; omega⟩, hφ_eq]
      rw [hj₀_int]; dsimp only
      rw [one_mul, one_mul, Real.tanh_neg]
      have ht : 0 ≤ Real.tanh (ε * zMax ⟨row.val - 10, hsub⟩) :=
        Real.tanh_nonneg (mul_nonneg hε.le (hzMax _))
      exact min_eq_left (by linarith)
    · intro j _ hne
      rw [twoLayer_Nvw_apply,
        ite_eq_right fun ⟨_, heq⟩ ↦ hne (Fin.ext (by dsimp only [j₀] at *; omega))]
      simp
    · exact fun h ↦ absurd (Finset.mem_univ j₀) h
  have hhiW : (∑ j : Fin row.1, max
      ((twoLayerTanhController K ε).toIsolated.Nvw row ⟨j.1, j.2.trans row.2⟩ *
        (twoLayerTanhController K ε).toIsolated.φ
          ((twoLayerTanhController K ε).toIsolated.preActInterval (-zMax) zMax
            ⟨j.1, j.2.trans row.2⟩).1)
      ((twoLayerTanhController K ε).toIsolated.Nvw row ⟨j.1, j.2.trans row.2⟩ *
        (twoLayerTanhController K ε).toIsolated.φ
          ((twoLayerTanhController K ε).toIsolated.preActInterval (-zMax) zMax
            ⟨j.1, j.2.trans row.2⟩).2)) =
      Real.tanh (ε * zMax ⟨row.val - 10, hsub⟩) := by
    rw [Finset.sum_eq_single j₀]
    · rw [twoLayer_Nvw_apply, ite_eq_left ⟨hsub, by dsimp [j₀]; omega⟩, hφ_eq]
      rw [hj₀_int]; dsimp only
      rw [one_mul, one_mul, Real.tanh_neg]
      have ht : 0 ≤ Real.tanh (ε * zMax ⟨row.val - 10, hsub⟩) :=
        Real.tanh_nonneg (mul_nonneg hε.le (hzMax _))
      exact max_eq_right (by linarith)
    · intro j _ hne
      rw [twoLayer_Nvw_apply,
        ite_eq_right fun ⟨_, heq⟩ ↦ hne (Fin.ext (by dsimp only [j₀] at *; omega))]
      simp
    · exact fun h ↦ absurd (Finset.mem_univ j₀) h
  rw [hloZ, hhiZ, hloW, hhiW, hvb]
  ext <;> simp

private lemma twoLayer_sector_error_le {n₀ : ℕ} (hn₀ : n₀ ≤ 10)
    (K : Matrix (Fin 1) (Fin n₀) ℝ) {ε : ℝ} (hε : 0 < ε)
    {zMax : Fin n₀ → ℝ} (hzMax : ∀ i, 0 < zMax i) :
    let ic := (twoLayerTanhController K ε).toIsolated
    let mφ := tanhSectorLowerVec (ic.preActLower (-zMax) zMax) (ic.preActUpper (-zMax) zMax)
    let rφ := tanhSectorUpperVec (twoLayerTanhController K ε).totalNeurons
    let Bz := ∑ c : Fin n₀, zMax c
    (∀ i, 0 < mφ i ∧ mφ i < 1) ∧
    (∀ i, 0 < (sectorCenter mφ rφ *ᵥ (1 : Fin _ → ℝ)) i ∧
      (sectorCenter mφ rφ *ᵥ (1 : Fin _ → ℝ)) i < 1) ∧
    (∀ i, i.val < n₀ ∨ (10 ≤ i.val ∧ i.val - 10 < n₀) →
      1 - (sectorCenter mφ rφ *ᵥ (1 : Fin _ → ℝ)) i ≤ (ε * Bz) ^ 2 / 6 ∧
      0 ≤ (sectorRadius mφ rφ *ᵥ (1 : Fin _ → ℝ)) i ∧
      (sectorRadius mφ rφ *ᵥ (1 : Fin _ → ℝ)) i ≤ (ε * Bz) ^ 2 / 6) := by
  dsimp only
  set ic := (twoLayerTanhController K ε).toIsolated
  set mφ := tanhSectorLowerVec (ic.preActLower (-zMax) zMax) (ic.preActUpper (-zMax) zMax)
  set rφ := tanhSectorUpperVec (twoLayerTanhController K ε).totalNeurons
  set Bz : ℝ := ∑ c : Fin n₀, zMax c
  have hz_nn : ∀ c, 0 ≤ zMax c := fun c ↦ (hzMax c).le
  have hm_bounds : ∀ i, 0 < mφ i ∧ mφ i < 1 := fun i ↦ by
    dsimp only [mφ]
    rw [tanhSectorLowerVec_apply]
    exact ⟨tanhSectorLower_pos _, tanhSectorLower_lt_one _⟩
  have hα_bounds : ∀ i, 0 < (sectorCenter mφ rφ *ᵥ (1 : Fin _ → ℝ)) i ∧
      (sectorCenter mφ rφ *ᵥ (1 : Fin _ → ℝ)) i < 1 := fun i ↦ by
    dsimp only [rφ]
    rw [sectorCenter_mulVec_apply, tanhSectorUpperVec_apply, Pi.one_apply, mul_one]
    obtain ⟨h0, h1⟩ := hm_bounds i
    exact ⟨by linarith, by linarith⟩
  refine ⟨hm_bounds, hα_bounds, fun i hi ↦ ?_⟩
  set Mi : ℝ := max |ic.preActLower (-zMax) zMax i| |ic.preActUpper (-zMax) zMax i|
  have hMi : 0 < Mi ∧ Mi ≤ ε * Bz := by
    rcases hi with h1 | ⟨h10, h2⟩
    · have hint := twoLayer_preActInterval_fst_lt_n0 hn₀ K hε hz_nn i h1
      have hlo : ic.preActLower (-zMax) zMax i = -(ε * zMax ⟨i.val, h1⟩) := by
        rw [IsolatedController.preActLower_def, hint]
      have hhi : ic.preActUpper (-zMax) zMax i = ε * zMax ⟨i.val, h1⟩ := by
        rw [IsolatedController.preActUpper_def, hint]
      have hpos : 0 < ε * zMax ⟨i.val, h1⟩ := mul_pos hε (hzMax _)
      have hMi_eq : Mi = ε * zMax ⟨i.val, h1⟩ := by
        dsimp only [Mi]; rw [hlo, hhi, abs_neg, abs_of_pos hpos, max_self]
      rw [hMi_eq]
      refine ⟨hpos, mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun c _ ↦ hz_nn c)
        (Finset.mem_univ _)) hε.le⟩
    · have hint := twoLayer_preActInterval_snd_lt_n0 hn₀ K hε hz_nn i h10 h2
      have hlo : ic.preActLower (-zMax) zMax i = -Real.tanh (ε * zMax ⟨i.val - 10, h2⟩) := by
        rw [IsolatedController.preActLower_def, hint]
      have hhi : ic.preActUpper (-zMax) zMax i = Real.tanh (ε * zMax ⟨i.val - 10, h2⟩) := by
        rw [IsolatedController.preActUpper_def, hint]
      have harg : 0 < ε * zMax ⟨i.val - 10, h2⟩ := mul_pos hε (hzMax _)
      have hpos : 0 < Real.tanh (ε * zMax ⟨i.val - 10, h2⟩) := by
        simpa only [Real.tanh_zero] using Real.tanh_strictMono harg
      have hMi_eq : Mi = Real.tanh (ε * zMax ⟨i.val - 10, h2⟩) := by
        dsimp only [Mi]; rw [hlo, hhi, abs_neg, abs_of_pos hpos, max_self]
      rw [hMi_eq]
      refine ⟨hpos, (tanh_lt_self_of_pos harg).le.trans (mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun c _ ↦ hz_nn c) (Finset.mem_univ _)) hε.le)⟩
  have h1m : 1 - mφ i ≤ (ε * Bz) ^ 2 / 3 := by
    have hgap := one_sub_tanhSectorLower_le hMi.1
    have hsq : Mi ^ 2 ≤ (ε * Bz) ^ 2 := pow_le_pow_left₀ hMi.1.le hMi.2 2
    have hm_eq : mφ i = tanhSectorLower Mi := by
      dsimp only [mφ, Mi]; rw [tanhSectorLowerVec_apply]
    linarith
  dsimp only [rφ]
  rw [sectorCenter_mulVec_apply, sectorRadius_mulVec_apply, tanhSectorUpperVec_apply,
    Pi.one_apply, mul_one, mul_one]
  refine ⟨by linarith, by linarith [(hm_bounds i).2], by linarith⟩

/-- Perturbation bounds on the four blocks of `(twoLayerTanhController K ε).toIsolated`'s
loop-transformed matrix `tanhNormalizedBlock (-zMax) zMax` when $n_0 \le 10$ and $\varepsilon > 0$.
-/
theorem twoLayerTanhController_tildeN_bounds {n₀ : ℕ} (hn₀ : n₀ ≤ 10)
    (K : Matrix (Fin 1) (Fin n₀) ℝ) {ε : ℝ} (hε : 0 < ε)
    {zMax : Fin n₀ → ℝ} (hzMax : ∀ i, 0 < zMax i) :
    let ic := (twoLayerTanhController K ε).toIsolated
    let tildeN := ic.tanhNormalizedBlock (-zMax) zMax
    let Bz := ∑ c : Fin n₀, zMax c
    let Kmax := ∑ c : Fin n₀, |K 0 c|
    (∀ c : Fin n₀, |tildeN.tildeNuz 0 c - K 0 c| ≤ |K 0 c| * (ε * Bz) ^ 2 / 3) ∧
    (∀ col : Fin (twoLayerTanhController K ε).totalNeurons,
      |tildeN.tildeNux 0 col| ≤ Kmax * Bz ^ 2 / 6 * ε) ∧
    (∀ (row : Fin (twoLayerTanhController K ε).totalNeurons) (c : Fin n₀),
      |tildeN.tildeNvz row c| ≤ ε) ∧
    (∀ (row col : Fin (twoLayerTanhController K ε).totalNeurons),
      |tildeN.tildeNvx row col| ≤ (ε * Bz) ^ 2 / 6) := by
  dsimp only
  set nn := twoLayerTanhController K ε
  set ic := nn.toIsolated
  set mφ := tanhSectorLowerVec (ic.preActLower (-zMax) zMax) (ic.preActUpper (-zMax) zMax)
  set rφ := tanhSectorUpperVec nn.totalNeurons
  set tildeN := ic.tanhNormalizedBlock (-zMax) zMax
  set Bz := ∑ c : Fin n₀, zMax c
  set Kmax := ∑ c : Fin n₀, |K 0 c|
  let α : Fin nn.totalNeurons → ℝ := fun i ↦ (mφ i + rφ i) / 2
  let βs : Fin nn.totalNeurons → ℝ := fun i ↦ (rφ i - mφ i) / 2
  have hsc_c : sectorCenter mφ rφ = Matrix.diagonal α := by rw [sectorCenter_def]
  have hsc_r : sectorRadius mφ rφ = Matrix.diagonal βs := by rw [sectorRadius_def]
  have hinv : (1 - ic.Nvw * sectorCenter mφ rφ)⁻¹ = 1 + ic.Nvw * Matrix.diagonal α := by
    rw [hsc_c]
    exact inv_one_sub_of_sq_eq_zero (twoLayer_Nvw_mul_diag_sq_eq_zero K ε α)
  obtain ⟨_, hα_bnd, hact⟩ := twoLayer_sector_error_le hn₀ K hε hzMax
  have hα_val : ∀ i, 0 < α i ∧ α i < 1 := fun i ↦ by
    have h := hα_bnd i
    simp only [sectorCenter_mulVec_apply, Pi.one_apply, mul_one] at h
    exact h
  have hact' : ∀ i, i.val < n₀ ∨ (10 ≤ i.val ∧ i.val - 10 < n₀) →
      1 - α i ≤ (ε * Bz) ^ 2 / 6 ∧ 0 ≤ βs i ∧ βs i ≤ (ε * Bz) ^ 2 / 6 := fun i hi ↦ by
    have h := hact i hi
    simp only [sectorCenter_mulVec_apply, sectorRadius_mulVec_apply, Pi.one_apply, mul_one] at h
    exact h
  have h20 : ∀ c : Fin n₀, c.val < 20 := fun c ↦ by have := c.isLt; omega
  have h20' : ∀ c : Fin n₀, 10 + c.val < 20 := fun c ↦ by have := c.isLt; omega
  have hBz_nn : 0 ≤ Bz := Finset.sum_nonneg fun c _ ↦ (hzMax c).le
  have hKmax_nn : 0 ≤ Kmax := Finset.sum_nonneg fun c _ ↦ abs_nonneg _
  have htildeN_vz : ∀ (row : Fin nn.totalNeurons) (c : Fin n₀),
      tildeN.tildeNvz row c =
        (if row.val = c.val then ε else 0) +
          (if row.val = 10 + c.val then
            α ⟨c.val, (h20 c).trans_eq (twoLayerTanhController_totalNeurons K ε).symm⟩ * ε
          else 0) := by
    intro row c
    dsimp only [tildeN]
    rw [loopTransformMap_tildeNvz, ic.linearBlock_Nvw,
      ic.linearBlock_Nvz, hinv, Matrix.add_mul, Matrix.one_mul, Matrix.add_apply,
      twoLayer_Nvz_apply hn₀]
    congr 1
    rw [Matrix.mul_apply]
    let kc : Fin nn.totalNeurons :=
      ⟨c.val, (h20 c).trans_eq (twoLayerTanhController_totalNeurons K ε).symm⟩
    rw [Finset.sum_eq_single kc]
    · rw [Matrix.mul_diagonal, twoLayer_Nvw_apply, twoLayer_Nvz_apply hn₀, ite_eq_left rfl]
      have hlt_c : kc.val < n₀ := c.isLt
      by_cases hrow : row.val = 10 + c.val
      · have hcond : kc.val < n₀ ∧ row.val = 10 + kc.val := ⟨hlt_c, hrow⟩
        rw [ite_eq_left hcond, ite_eq_left hrow, one_mul]
      · have hcond : ¬(kc.val < n₀ ∧ row.val = 10 + kc.val) := fun h ↦ hrow h.2
        rw [ite_eq_right hcond, ite_eq_right hrow]; ring
    · intro k _ hne
      rw [twoLayer_Nvz_apply hn₀, ite_eq_right (fun h ↦ hne (Fin.ext h)), mul_zero]
    · exact fun h ↦ absurd (Finset.mem_univ kc) h
  have htildeN_uz : ∀ c : Fin n₀,
      tildeN.tildeNuz 0 c =
        α ⟨10 + c.val, (h20' c).trans_eq (twoLayerTanhController_totalNeurons K ε).symm⟩ *
          α ⟨c.val, (h20 c).trans_eq (twoLayerTanhController_totalNeurons K ε).symm⟩ * K 0 c := by
    intro c
    dsimp only [tildeN]
    rw [loopTransformMap_tildeNuz, Matrix.mul_assoc,
      ← loopTransformMap_tildeNvz, ic.linearBlock_Nuz, ic.linearBlock_Nuw,
      FeedforwardController.toIsolated_Nuz_eq_zero_of_pos nn zero_lt_two, zero_add,
      hsc_c, Matrix.mul_apply]
    let kc' : Fin nn.totalNeurons :=
      ⟨10 + c.val, (h20' c).trans_eq (twoLayerTanhController_totalNeurons K ε).symm⟩
    rw [Finset.sum_eq_single kc']
    · rw [Matrix.mul_diagonal, twoLayer_Nuw_apply]
      have hc' : 10 ≤ kc'.val ∧ kc'.val - 10 < n₀ :=
        ⟨by dsimp [kc']; omega, by dsimp [kc']; omega⟩
      rw [dite_eq_left_of_eq_true (eq_true hc')]
      change _ * (loopTransformMap ic.linearBlock mφ rφ).tildeNvz kc' c = _
      have htrw : (loopTransformMap ic.linearBlock mφ rφ).tildeNvz kc' c = tildeN.tildeNvz kc' c :=
        rfl
      rw [htrw, htildeN_vz]
      have hneq : kc'.val ≠ c.val := by dsimp [kc']; omega
      have heq : kc'.val = 10 + c.val := rfl
      rw [ite_eq_right hneq, zero_add, ite_eq_left heq]
      have hc_eq : (⟨kc'.val - 10, hc'.2⟩ : Fin n₀) = c := Fin.ext (by dsimp [kc']; omega)
      rw [hc_eq]
      field_simp [hε.ne']
      dsimp only [kc']
      ring
    · intro m _ hm
      rw [Matrix.mul_diagonal, twoLayer_Nuw_apply]
      by_cases hm_cond : 10 ≤ m.val ∧ m.val - 10 < n₀
      · rw [dite_eq_left_of_eq_true (eq_true hm_cond)]
        have htrw : (loopTransformMap ic.linearBlock mφ rφ).tildeNvz m c = tildeN.tildeNvz m c :=
          rfl
        rw [htrw, htildeN_vz]
        have hneq1 : m.val ≠ c.val := by have := c.isLt; omega
        have hneq2 : m.val ≠ 10 + c.val := fun h ↦ hm (Fin.ext h)
        rw [ite_eq_right hneq1, ite_eq_right hneq2, add_zero, mul_zero]
      · rw [dite_eq_right_of_eq_false (eq_false hm_cond), zero_mul, zero_mul]
    · exact fun h ↦ absurd (Finset.mem_univ kc') h
  have htildeN_vx : ∀ (row col : Fin nn.totalNeurons),
      tildeN.tildeNvx row col =
        if col.val < n₀ ∧ row.val = 10 + col.val then βs col else 0 := by
    intro row col
    dsimp only [tildeN]
    rw [loopTransformMap_tildeNvx, ic.linearBlock_Nvw,
      hinv, hsc_r, Matrix.add_mul, Matrix.one_mul, Matrix.add_apply]
    have hquad :
        ((ic.Nvw * Matrix.diagonal α) * (ic.Nvw * Matrix.diagonal βs)) row col = 0 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun mid _ ↦ ?_
      rw [Matrix.mul_diagonal, Matrix.mul_diagonal, twoLayer_Nvw_apply, twoLayer_Nvw_apply]
      by_cases h1 : mid.val < n₀ ∧ row.val = 10 + mid.val
      · have h2 : ¬(col.val < n₀ ∧ mid.val = 10 + col.val) := fun h ↦ by omega
        rw [ite_eq_right h2, zero_mul, mul_zero]
      · rw [ite_eq_right h1, zero_mul, zero_mul]
    rw [hquad, add_zero, Matrix.mul_diagonal, twoLayer_Nvw_apply]
    split_ifs <;> simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c
    rw [htildeN_uz c]
    set idx1 : Fin nn.totalNeurons :=
      ⟨10 + c.val, (h20' c).trans_eq (twoLayerTanhController_totalNeurons K ε).symm⟩
    set idx0 : Fin nn.totalNeurons :=
      ⟨c.val, (h20 c).trans_eq (twoLayerTanhController_totalNeurons K ε).symm⟩
    have ha1 := hα_val idx1
    have ha0 := hα_val idx0
    have hg1 : 1 - α idx1 ≤ (ε * Bz) ^ 2 / 6 :=
      (hact' idx1 (Or.inr ⟨by dsimp [idx1]; omega, by dsimp [idx1]; omega⟩)).1
    have hg0 : 1 - α idx0 ≤ (ε * Bz) ^ 2 / 6 :=
      (hact' idx0 (Or.inl c.isLt)).1
    have hprod_le : 1 - α idx1 * α idx0 ≤ (ε * Bz) ^ 2 / 3 := by
      have hid : 1 - α idx1 * α idx0 = (1 - α idx1) + α idx1 * (1 - α idx0) := by ring
      have hmul : α idx1 * (1 - α idx0) ≤ 1 * (1 - α idx0) :=
        mul_le_mul_of_nonneg_right ha1.2.le (by linarith [ha0.2])
      linarith
    have hdiff_abs : |α idx1 * α idx0 - 1| = 1 - α idx1 * α idx0 := by
      rw [abs_of_nonpos (by nlinarith [ha1.1, ha1.2, ha0.1, ha0.2])]; ring
    have heq : α idx1 * α idx0 * K 0 c - K 0 c = (α idx1 * α idx0 - 1) * K 0 c := by ring
    rw [heq, abs_mul, hdiff_abs]
    calc (1 - α idx1 * α idx0) * |K 0 c|
        ≤ ((ε * Bz) ^ 2 / 3) * |K 0 c| := mul_le_mul_of_nonneg_right hprod_le (abs_nonneg _)
      _ = |K 0 c| * (ε * Bz) ^ 2 / 3 := by ring
  · intro col
    dsimp only [tildeN]
    rw [loopTransformMap_tildeNux, Matrix.mul_assoc,
      ← loopTransformMap_tildeNvx, ic.linearBlock_Nuw, Matrix.add_apply, hsc_r, hsc_c]
    by_cases hcol : col.val < n₀
    · have hlt10 : col.val < 10 := Nat.lt_of_lt_of_le hcol hn₀
      have h1 : (ic.Nuw * Matrix.diagonal βs) 0 col = 0 := by
        rw [Matrix.mul_diagonal, twoLayer_Nuw_apply,
          dite_eq_right_of_eq_false (eq_false (by omega)), zero_mul]
      let kcol' : Fin nn.totalNeurons :=
        ⟨10 + col.val, by
          have htot : nn.totalNeurons = 20 := twoLayerTanhController_totalNeurons K ε
          omega⟩
      have h2 : ((ic.Nuw * Matrix.diagonal α) *
          (loopTransformMap ic.linearBlock mφ rφ).tildeNvx) 0 col =
          (1 / ε) * K 0 ⟨col.val, hcol⟩ * α kcol' * βs col := by
        rw [Matrix.mul_apply, Finset.sum_eq_single kcol']
        · rw [Matrix.mul_diagonal, twoLayer_Nuw_apply]
          have hcond : 10 ≤ kcol'.val ∧ kcol'.val - 10 < n₀ :=
            ⟨by dsimp [kcol']; omega, by dsimp [kcol']; omega⟩
          rw [dite_eq_left_of_eq_true (eq_true hcond)]
          have htrw : (loopTransformMap ic.linearBlock mφ rφ).tildeNvx kcol' col =
              tildeN.tildeNvx kcol' col := rfl
          rw [htrw, htildeN_vx, ite_eq_left ⟨hcol, rfl⟩]
          have hc_eq : (⟨kcol'.val - 10, hcond.2⟩ : Fin n₀) = ⟨col.val, hcol⟩ :=
            Fin.ext (by dsimp [kcol']; omega)
          rw [hc_eq]
        · intro m _ hm
          have htrw : (loopTransformMap ic.linearBlock mφ rφ).tildeNvx m col =
              tildeN.tildeNvx m col := rfl
          rw [htrw, htildeN_vx, ite_eq_right fun ⟨_, heq⟩ ↦ hm (Fin.ext heq), mul_zero]
        · exact fun h ↦ absurd (Finset.mem_univ kcol') h
      rw [h1, zero_add, h2]
      obtain ⟨_, hβ_nn, hβ_le⟩ := hact' col (Or.inl hcol)
      obtain ⟨ha0, ha1⟩ := hα_val kcol'
      have hK_le : |K 0 ⟨col.val, hcol⟩| ≤ Kmax :=
        Finset.single_le_sum (fun c _ ↦ abs_nonneg (K 0 c)) (Finset.mem_univ _)
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr hε), abs_of_pos ha0,
        abs_of_nonneg hβ_nn]
      have hstep : (1 / ε) * |K 0 ⟨col.val, hcol⟩| * α kcol' * βs col ≤
          (1 / ε) * Kmax * 1 * ((ε * Bz) ^ 2 / 6) := by
        have h12 : (1 / ε) * |K 0 ⟨col.val, hcol⟩| ≤ (1 / ε) * Kmax :=
          mul_le_mul_of_nonneg_left hK_le (one_div_pos.mpr hε).le
        have h123 : (1 / ε) * |K 0 ⟨col.val, hcol⟩| * α kcol' ≤ (1 / ε) * Kmax * 1 :=
          mul_le_mul h12 ha1.le ha0.le (by positivity)
        exact mul_le_mul h123 hβ_le hβ_nn (by positivity)
      calc _ ≤ (1 / ε) * Kmax * 1 * ((ε * Bz) ^ 2 / 6) := hstep
        _ = Kmax * Bz ^ 2 / 6 * ε := by field_simp [hε.ne']
    · have h2 : ((ic.Nuw * Matrix.diagonal α) *
          (loopTransformMap ic.linearBlock mφ rφ).tildeNvx) 0 col = 0 := by
        rw [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun m _ ↦ ?_
        have htrw : (loopTransformMap ic.linearBlock mφ rφ).tildeNvx m col =
            tildeN.tildeNvx m col := rfl
        rw [htrw, htildeN_vx, ite_eq_right (fun h ↦ hcol h.1), mul_zero]
      rw [h2, add_zero, Matrix.mul_diagonal, twoLayer_Nuw_apply]
      by_cases hc : 10 ≤ col.val ∧ col.val - 10 < n₀
      · rw [dite_eq_left_of_eq_true (eq_true hc)]
        obtain ⟨_, hβ_nn, hβ_le⟩ := hact' col (Or.inr hc)
        have hK_le : |K 0 ⟨col.val - 10, hc.2⟩| ≤ Kmax :=
          Finset.single_le_sum (fun c _ ↦ abs_nonneg (K 0 c)) (Finset.mem_univ _)
        rw [abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr hε), abs_of_nonneg hβ_nn]
        have hstep : (1 / ε) * |K 0 ⟨col.val - 10, hc.2⟩| * βs col ≤
            (1 / ε) * Kmax * ((ε * Bz) ^ 2 / 6) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hK_le (one_div_pos.mpr hε).le) hβ_le hβ_nn
            (by positivity)
        calc _ ≤ (1 / ε) * Kmax * ((ε * Bz) ^ 2 / 6) := hstep
          _ = Kmax * Bz ^ 2 / 6 * ε := by field_simp [hε.ne']
      · rw [dite_eq_right_of_eq_false (eq_false hc), zero_mul, abs_zero]
        positivity
  · intro row c
    rw [htildeN_vz row c]
    set kc : Fin nn.totalNeurons :=
      ⟨c.val, (h20 c).trans_eq (twoLayerTanhController_totalNeurons K ε).symm⟩
    obtain ⟨ha0, ha1⟩ := hα_val kc
    by_cases h1 : row.val = c.val
    · have h2 : row.val ≠ 10 + c.val := by omega
      rw [ite_eq_left h1, ite_eq_right h2, add_zero, abs_of_pos hε]
    · by_cases h2 : row.val = 10 + c.val
      · rw [ite_eq_right h1, ite_eq_left h2, zero_add, abs_of_pos (mul_pos ha0 hε)]
        nlinarith
      · rw [ite_eq_right h1, ite_eq_right h2, add_zero, abs_zero]
        exact hε.le
  · intro row col
    rw [htildeN_vx row col]
    by_cases hc : col.val < n₀ ∧ row.val = 10 + col.val
    · rw [ite_eq_left hc]
      obtain ⟨_, hβ_nn, hβ_le⟩ := hact' col (Or.inl hc.1)
      rw [abs_of_nonneg hβ_nn]
      exact hβ_le
    · rw [ite_eq_right hc, abs_zero]
      positivity

end Papers.arxiv_2511_11997
