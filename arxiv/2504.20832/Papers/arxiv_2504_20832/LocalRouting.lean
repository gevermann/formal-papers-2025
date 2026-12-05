module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisa Bäumer, David Sutter, Stefan Woerner,
   "Approximate Quantum Fourier Transform in Logarithmic Depth on a Line", arXiv:2504.20832,
   https://arxiv.org/abs/2504.20832. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_20832.DynamicCore
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Classical Reversible Unitaries, Single-Qubit Layers, 1D Local Routing, and Barenco Toffoli

This module provides nearest-neighbor 1D routing circuits (`swapPairCircuit`, `gateSpanCircuit`),
multi-qubit classical reversible unitaries (`cnotUnitary`, `toffoliUnitary`, `swapUnitary`),
parallel single-qubit layers (`singleQubitLayer`), and Barenco's 5-gate 1D Toffoli decomposition
(`toffoli3LineCircuit`, `localToffoliCircuit`) for `arXiv:2504.20832`.

## Main definitions

* `cnotUnitary`, `toffoliUnitary`, `swapUnitary`: canonical classical reversible unitaries on
  arbitrary wires of a `W`-qubit register.
* `singleQubitLayer`: depth-1 parallel layer of single-qubit gates on a nodup wire list.
* `swapPairCircuit`, `swapPairAnyCircuit`, `gateSpanCircuit`: exact 1D SWAP and 2-qubit gate
  routing over a contiguous span `[a, b]` leaving intermediate qubits untouched.
* `toffoli3LineCircuit`, `localToffoliCircuit`: Barenco's 5-gate Toffoli (depth 7 on 3 contiguous
  qubits) and general 1D local Toffoli on any 3 distinct wires inside `[lo, hi]`.

## Main results

* `matrix_singleQubitLayer_apply`, `matrix_swapPairCircuit`, `matrix_gateSpanCircuit_cnot`:
  exact unitary matrices of single-qubit layers, span SWAPs, and span CNOTs.
* `matrix_toffoli3LineCircuit`, `matrix_localToffoliCircuit`: exact Toffoli semantics.
-/

public section

namespace Papers.arxiv_2504_20832

open Matrix Finset Cslib.Quantum
open scoped ComplexOrder

/-! ### Classical Reversible Unitaries (`cnotUnitary`, `toffoliUnitary`, `swapUnitary`) -/

/-- Exact CNOT unitary `|x⟩ ↦ |Function.update x t (x t ^^ x c)⟩` on arbitrary wires `c ≠ t`. -/
noncomputable def cnotUnitary {W : ℕ} (c t : Fin W) (hct : c ≠ t) :
    unitaryGroup (Fin W → Bool) ℂ :=
  Gate.ofInvolutive (fun x => Function.update x t (x t ^^ x c)) fun x => by
    funext q
    by_cases hq : q = t
    · subst hq; simp [Function.update, hct]
    · simp [Function.update, hq]

theorem cnotUnitary_apply {W : ℕ} (c t : Fin W) (hct : c ≠ t) (y x : Fin W → Bool) :
    (cnotUnitary c t hct : Matrix _ _ ℂ) y x =
      if y = Function.update x t (x t ^^ x c) then 1 else 0 :=
  Gate.ofPerm_apply _ y x

theorem cnotUnitary_mul_self {W : ℕ} (c t : Fin W) (hct : c ≠ t) :
    cnotUnitary c t hct * cnotUnitary c t hct = 1 := by
  apply Subtype.ext; ext y x
  rw [Submonoid.coe_mul, Matrix.mul_apply, Submonoid.coe_one, Matrix.one_apply,
    Finset.sum_eq_single (Function.update x t (x t ^^ x c))]
  · rw [cnotUnitary_apply, cnotUnitary_apply, ite_eq_left rfl, mul_one]
    have hinv : Function.update (Function.update x t (x t ^^ x c)) t
        (Function.update x t (x t ^^ x c) t ^^ Function.update x t (x t ^^ x c) c) = x := by
      funext q
      by_cases hq : q = t
      · subst hq; simp [Function.update, hct]
      · simp [Function.update, hq]
    rw [hinv]
  · intro z _ hz; rw [cnotUnitary_apply c t hct z x, ite_eq_right hz, mul_zero]
  · simp

theorem actsOnlyOn_cnotUnitary {W : ℕ} (c t : Fin W) (hct : c ≠ t) :
    ActsOnlyOn ({c, t} : Finset (Fin W)) (cnotUnitary c t hct : Matrix _ _ ℂ) := by
  refine ⟨fun y x ⟨q, hq, hne⟩ => ?_, fun y x y' x' hS hout hout' => ?_⟩
  · rw [cnotUnitary_apply, ite_eq_right]
    intro h; apply hne
    have hqt : q ≠ t := fun h' => hq (by simp [h'])
    simpa [Function.update, hqt] using congrFun h q
  · rw [cnotUnitary_apply, cnotUnitary_apply]
    have hiff : (y = Function.update x t (x t ^^ x c)) ↔
        (y' = Function.update x' t (x' t ^^ x' c)) := by
      have hc := hS c (by simp)
      have ht := hS t (by simp)
      constructor <;> intro h <;> funext q
      · by_cases hqt : q = t
        · subst hqt; simp only [Function.update_self]
          rw [← ht.1, ← ht.2, ← hc.2]; simpa using congrFun h q
        · simp only [Function.update_of_ne hqt]
          by_cases hqc : q = c
          · subst hqc; rw [← hc.1, ← hc.2]; simpa [hqt] using congrFun h q
          · exact hout' q (by simp [hqc, hqt])
      · by_cases hqt : q = t
        · subst hqt; simp only [Function.update_self]
          rw [ht.1, ht.2, hc.2]; simpa using congrFun h q
        · simp only [Function.update_of_ne hqt]
          by_cases hqc : q = c
          · subst hqc; rw [hc.1, hc.2]; simpa [hqt] using congrFun h q
          · exact hout q (by simp [hqc, hqt])
    exact if_congr hiff rfl rfl

/-- Exact Toffoli unitary `|x⟩ ↦ |Function.update x t (x t ^^ (x c₁ && x c₂))⟩`. -/
noncomputable def toffoliUnitary {W : ℕ} (c₁ c₂ t : Fin W) (h1t : c₁ ≠ t) (h2t : c₂ ≠ t) :
    unitaryGroup (Fin W → Bool) ℂ :=
  Gate.ofInvolutive (fun x => Function.update x t (x t ^^ (x c₁ && x c₂))) fun x => by
    funext q
    by_cases hq : q = t
    · subst hq; simp [Function.update, h1t, h2t]
    · simp [Function.update, hq]

theorem toffoliUnitary_apply {W : ℕ} (c₁ c₂ t : Fin W) (h1t : c₁ ≠ t) (h2t : c₂ ≠ t)
    (y x : Fin W → Bool) :
    (toffoliUnitary c₁ c₂ t h1t h2t : Matrix _ _ ℂ) y x =
      if y = Function.update x t (x t ^^ (x c₁ && x c₂)) then 1 else 0 :=
  Gate.ofPerm_apply _ y x

theorem toffoliUnitary_mul_self {W : ℕ} (c₁ c₂ t : Fin W) (h1t : c₁ ≠ t) (h2t : c₂ ≠ t) :
    toffoliUnitary c₁ c₂ t h1t h2t * toffoliUnitary c₁ c₂ t h1t h2t = 1 := by
  apply Subtype.ext; ext y x
  rw [Submonoid.coe_mul, Matrix.mul_apply, Submonoid.coe_one, Matrix.one_apply,
    Finset.sum_eq_single (Function.update x t (x t ^^ (x c₁ && x c₂)))]
  · rw [toffoliUnitary_apply, toffoliUnitary_apply, ite_eq_left rfl, mul_one]
    have hinv : Function.update (Function.update x t (x t ^^ (x c₁ && x c₂))) t
        (Function.update x t (x t ^^ (x c₁ && x c₂)) t ^^
          (Function.update x t (x t ^^ (x c₁ && x c₂)) c₁ &&
           Function.update x t (x t ^^ (x c₁ && x c₂)) c₂)) = x := by
      funext q
      by_cases hq : q = t
      · subst hq; simp [Function.update, h1t, h2t]
      · simp [Function.update, hq]
    rw [hinv]
  · intro z _ hz; rw [toffoliUnitary_apply c₁ c₂ t h1t h2t z x, ite_eq_right hz, mul_zero]
  · simp

theorem actsOnlyOn_toffoliUnitary {W : ℕ} (c₁ c₂ t : Fin W) (h1t : c₁ ≠ t) (h2t : c₂ ≠ t) :
    ActsOnlyOn ({c₁, c₂, t} : Finset (Fin W)) (toffoliUnitary c₁ c₂ t h1t h2t : Matrix _ _ ℂ) := by
  refine ⟨fun y x ⟨q, hq, hne⟩ => ?_, fun y x y' x' hS hout hout' => ?_⟩
  · rw [toffoliUnitary_apply, ite_eq_right]
    intro h; apply hne
    have hqt : q ≠ t := fun h' => hq (by simp [h'])
    simpa [Function.update, hqt] using congrFun h q
  · rw [toffoliUnitary_apply, toffoliUnitary_apply]
    have hiff : (y = Function.update x t (x t ^^ (x c₁ && x c₂))) ↔
        (y' = Function.update x' t (x' t ^^ (x' c₁ && x' c₂))) := by
      have hc1 := hS c₁ (by simp)
      have hc2 := hS c₂ (by simp)
      have ht := hS t (by simp)
      constructor <;> intro h <;> funext q
      · by_cases hqt : q = t
        · subst hqt; simp only [Function.update_self]
          rw [← ht.1, ← ht.2, ← hc1.2, ← hc2.2]; simpa using congrFun h q
        · simp only [Function.update_of_ne hqt]
          by_cases hq1 : q = c₁
          · subst hq1; rw [← hc1.1, ← hc1.2]; simpa [hqt] using congrFun h q
          · by_cases hq2 : q = c₂
            · subst hq2; rw [← hc2.1, ← hc2.2]; simpa [hqt] using congrFun h q
            · exact hout' q (by simp [hq1, hq2, hqt])
      · by_cases hqt : q = t
        · subst hqt; simp only [Function.update_self]
          rw [ht.1, ht.2, hc1.2, hc2.2]; simpa using congrFun h q
        · simp only [Function.update_of_ne hqt]
          by_cases hq1 : q = c₁
          · subst hq1; rw [hc1.1, hc1.2]; simpa [hqt] using congrFun h q
          · by_cases hq2 : q = c₂
            · subst hq2; rw [hc2.1, hc2.2]; simpa [hqt] using congrFun h q
            · exact hout q (by simp [hq1, hq2, hqt])
    exact if_congr hiff rfl rfl

/-- Exact transposition unitary swapping qubits `i` and `j`. -/
noncomputable def swapUnitary {W : ℕ} (i j : Fin W) : unitaryGroup (Fin W → Bool) ℂ :=
  permUnitary (wirePerm (Equiv.swap i j))

theorem swapUnitary_apply {W : ℕ} (i j : Fin W) (y x : Fin W → Bool) :
    (swapUnitary i j : Matrix _ _ ℂ) y x = if y = x ∘ Equiv.swap i j then 1 else 0 := by
  change (permUnitary (wirePerm (Equiv.swap i j)) : Matrix _ _ ℂ) y x = _
  rw [permUnitary_apply]
  rfl

theorem star_swapUnitary {W : ℕ} (i j : Fin W) : star (swapUnitary i j) = swapUnitary i j := by
  rw [swapUnitary, permUnitary_wirePerm_symm, Equiv.symm_swap]

theorem swapUnitary_mul_self {W : ℕ} (i j : Fin W) : swapUnitary i j * swapUnitary i j = 1 := by
  have h : (Equiv.swap i j).trans (Equiv.swap i j) = Equiv.refl (Fin W) := by ext k; simp
  rw [swapUnitary, permUnitary_wirePerm_mul, h, permUnitary_wirePerm_refl]

/-! ### Parallel Single-Qubit Layer (`singleQubitLayer`) -/

/-- A depth-1 parallel layer applying single-qubit gate `g q` to each wire `q` in a nodup list. -/
noncomputable def singleQubitLayer {W : ℕ} (qs : List (Fin W)) (hnd : qs.Nodup)
    (g : Fin W → Gate 1) : LineLayer W :=
  ⟨qs.map fun q => LineGate.single q (g q), by
    rw [List.pairwise_map]
    exact hnd.imp fun {q₁ q₂} hne => by simp [LineGate.support_single, hne]⟩

theorem support_singleQubitLayer {W : ℕ} (qs : List (Fin W)) (hnd : qs.Nodup)
    (g : Fin W → Gate 1) (q : Fin W) :
    q ∈ (singleQubitLayer qs hnd g).support ↔ q ∈ qs := by
  rw [LineLayer.mem_support_iff]
  simp only [singleQubitLayer, List.mem_map]
  constructor
  · rintro ⟨_, ⟨q', hq', rfl⟩, hmem⟩
    simp only [LineGate.support_single, Finset.mem_singleton] at hmem
    rwa [hmem]
  · intro hq
    exact ⟨LineGate.single q (g q), ⟨q, hq, rfl⟩, by simp [LineGate.support_single]⟩

theorem matrix_singleQubitLayer_apply {W : ℕ} (qs : List (Fin W)) (hnd : qs.Nodup)
    (g : Fin W → Gate 1) (y x : Fin W → Bool) :
    ((singleQubitLayer qs hnd g).matrix : Matrix _ _ ℂ) y x =
      if ∀ q, q ∉ qs → y q = x q then
        (qs.map fun q =>
          (g q : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => y q) (fun _ => x q)).prod
      else 0 := by
  induction qs generalizing y x with
  | nil =>
    change ((⟨[], List.Pairwise.nil⟩ : LineLayer W).matrix : Matrix _ _ ℂ) y x = _
    rw [LineLayer.matrix_mk_nil, Submonoid.coe_one, Matrix.one_apply]
    simp [funext_iff]
  | cons q₀ rest ih =>
    have hcons := List.nodup_cons.mp hnd
    change ((⟨LineGate.single q₀ (g q₀) :: rest.map (fun q => LineGate.single q (g q)), _⟩ :
      LineLayer W).matrix : Matrix _ _ ℂ) y x = _
    rw [LineLayer.matrix_mk_cons, Submonoid.coe_mul, Matrix.mul_apply]
    let z₀ : Fin W → Bool := Function.update x q₀ (y q₀)
    rw [Finset.sum_eq_single z₀]
    · have h1 := ih hcons.2 y z₀
      change ((singleQubitLayer rest hcons.2 g).matrix : Matrix _ _ ℂ) y z₀ *
        ((LineGate.single q₀ (g q₀)).toPlacedGate.matrix : Matrix _ _ ℂ) z₀ x = _
      rw [h1]
      have hgate : ((LineGate.single q₀ (g q₀)).toPlacedGate.matrix : Matrix _ _ ℂ) z₀ x =
          (g q₀ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => y q₀) (fun _ => x q₀) := by
        change (place (LineGate.singleEmb q₀) (g q₀) : Matrix _ _ ℂ) z₀ x = _
        rw [place_apply, ite_eq_left]
        · have hf1 : z₀ ∘ LineGate.singleEmb q₀ = fun _ => y q₀ := by funext _; simp [z₀]
          have hf2 : x ∘ LineGate.singleEmb q₀ = fun _ => x q₀ := rfl
          rw [hf1, hf2]
        · intro q hq
          have hne : q ≠ q₀ := fun h => hq ⟨0, h.symm⟩
          simp [z₀, hne]
      rw [hgate]
      have hiff : (∀ q, q ∉ rest → y q = z₀ q) ↔ (∀ q, q ∉ q₀ :: rest → y q = x q) := by
        constructor
        · intro h q hq
          have hq0 : q ≠ q₀ := fun h' => hq (by simp [h'])
          have hqr : q ∉ rest := fun h' => hq (by simp [h'])
          simpa [z₀, hq0] using h q hqr
        · intro h q hqr
          by_cases hq0 : q = q₀
          · subst hq0; simp [z₀]
          · simp only [z₀, Function.update_of_ne hq0]
            exact h q (by simp [hq0, hqr])
      by_cases hc : ∀ q, q ∉ q₀ :: rest → y q = x q
      · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc, List.map_cons, List.prod_cons, mul_comm]
        congr 2
        refine List.map_congr_left fun q hq => ?_
        have hne : q ≠ q₀ := fun h => hcons.1 (h ▸ hq)
        simp [z₀, hne]
      · rw [ite_eq_right (fun h => hc (hiff.mp h)), ite_eq_right hc, zero_mul]
    · intro z _ hz
      change _ * (place (LineGate.singleEmb q₀) (g q₀) : Matrix _ _ ℂ) z x = 0
      rw [place_apply]
      by_cases hzx : ∀ q, (¬∃ i : Fin 1, LineGate.singleEmb q₀ i = q) → z q = x q
      · have hne : z q₀ ≠ y q₀ := by
          intro hq0; apply hz; funext q
          by_cases hq : q = q₀
          · subst hq; simp [z₀, hq0]
          · simp only [z₀, Function.update_of_ne hq]
            exact hzx q fun ⟨_, hi⟩ => hq hi.symm
        have h1 : ((singleQubitLayer rest hcons.2 g).matrix : Matrix _ _ ℂ) y z = 0 := by
          rw [ih hcons.2 y z, ite_eq_right]
          intro h; exact hne (h q₀ hcons.1).symm
        change ((singleQubitLayer rest hcons.2 g).matrix : Matrix _ _ ℂ) y z * _ = 0
        rw [h1, zero_mul]
      · rw [ite_eq_right hzx, mul_zero]
    · simp

/-! ### Exact 1D Span SWAP (`swapPairCircuit`) and Span 2-Qubit Gate (`gateSpanCircuit`) -/

/-- Bubble qubit `a` right to `b` via `b - a` adjacent SWAPs (`[a, a+1], ..., [b-1, b]`). -/
noncomputable def bubbleRightCircuit {W : ℕ} (a b : ℕ) (hb : b < W) : LineCircuit W :=
  if h : a < b then
    LineLayer.singleton (.adj ⟨a, by omega⟩ (by dsimp only; omega) swapGate) ::
      bubbleRightCircuit (a + 1) b hb
  else []
termination_by b - a

theorem depth_bubbleRightCircuit {W : ℕ} (a b : ℕ) (hb : b < W) :
    (bubbleRightCircuit a b hb).depth = b - a := by
  unfold bubbleRightCircuit
  split_ifs with h
  · rw [LineCircuit.depth_cons, depth_bubbleRightCircuit (a + 1) b hb]; omega
  · simp [LineCircuit.depth_nil]; omega
termination_by b - a

theorem support_bubbleRightCircuit {W : ℕ} (a b : ℕ) (hb : b < W) (q : Fin W)
    (hq : q ∈ (bubbleRightCircuit a b hb).support) : a ≤ q.val ∧ q.val ≤ b := by
  unfold bubbleRightCircuit at hq
  split_ifs at hq with h
  · rw [LineCircuit.support_cons, Finset.mem_union] at hq
    rcases hq with hq | hq
    · rw [LineLayer.support_singleton] at hq
      simp only [LineGate.support_adj, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl <;> dsimp only <;> omega
    · have := support_bubbleRightCircuit (a + 1) b hb q hq; omega
  · simp [LineCircuit.support_nil] at hq
termination_by b - a

/-- Exact `swapUnitary ⟨a, _⟩ ⟨b, _⟩` on a 1D line in depth `≤ 2 * (b - a)` with support in
`[a, b]` (leaves all intermediate qubits completely unchanged). -/
noncomputable def swapPairCircuit {W : ℕ} (a b : ℕ) (hb : b < W) : LineCircuit W :=
  if h : a < b then
    bubbleRightCircuit a b hb ++ (bubbleRightCircuit a (b - 1) (by omega)).adjoint
  else []

theorem depth_swapPairCircuit_le {W : ℕ} (a b : ℕ) (hb : b < W) :
    (swapPairCircuit a b hb).depth ≤ 2 * (b - a) := by
  unfold swapPairCircuit
  split_ifs with h
  · rw [LineCircuit.depth_append, LineCircuit.depth_adjoint, depth_bubbleRightCircuit,
      depth_bubbleRightCircuit]
    omega
  · simp [LineCircuit.depth_nil]

theorem support_swapPairCircuit {W : ℕ} (a b : ℕ) (hb : b < W) (q : Fin W)
    (hq : q ∈ (swapPairCircuit a b hb).support) : a ≤ q.val ∧ q.val ≤ b := by
  unfold swapPairCircuit at hq
  split_ifs at hq with h
  · rw [LineCircuit.support_append, LineCircuit.support_adjoint, Finset.mem_union] at hq
    rcases hq with hq | hq
    · exact support_bubbleRightCircuit a b hb q hq
    · have := support_bubbleRightCircuit a (b - 1) (by omega) q hq; omega
  · simp [LineCircuit.support_nil] at hq

private theorem placed_adj_swapGate_eq_swapUnitary {W : ℕ} (q : Fin W) (hq : q.val + 1 < W) :
    (LineGate.adj q hq swapGate).toPlacedGate.matrix = swapUnitary q ⟨q.val + 1, hq⟩ :=
  placed_swap_matrix q hq

private def cycleRightPerm {W : ℕ} (a b : ℕ) (hab : a ≤ b) (hb : b < W) : Equiv.Perm (Fin W) where
  toFun i :=
    if h1 : a ≤ i.val ∧ i.val < b then ⟨i.val + 1, by omega⟩
    else if h2 : i.val = b then ⟨a, by omega⟩
    else i
  invFun i :=
    if h1 : a < i.val ∧ i.val ≤ b then ⟨i.val - 1, by omega⟩
    else if h2 : i.val = a then ⟨b, hb⟩
    else i
  left_inv i := by
    apply Fin.ext; dsimp only
    by_cases h1 : a ≤ i.val ∧ i.val < b
    · simp only [dite_eq_left h1]
      simp only [dite_eq_left (by omega : a < i.val + 1 ∧ i.val + 1 ≤ b)]; omega
    · simp only [dite_eq_right h1]
      by_cases h2 : i.val = b
      · simp only [dite_eq_left h2]
        simp only [dite_eq_right (by omega : ¬(a < a ∧ a ≤ b)), dite_true]; omega
      · simp only [dite_eq_right h2]
        simp only [dite_eq_right (by omega : ¬(a < i.val ∧ i.val ≤ b)),
          dite_eq_right (by omega : ¬i.val = a)]
  right_inv i := by
    apply Fin.ext; dsimp only
    by_cases h1 : a < i.val ∧ i.val ≤ b
    · simp only [dite_eq_left h1]
      simp only [dite_eq_left (by omega : a ≤ i.val - 1 ∧ i.val - 1 < b)]; omega
    · simp only [dite_eq_right h1]
      by_cases h2 : i.val = a
      · simp only [dite_eq_left h2]
        simp only [dite_eq_right (by omega : ¬(a ≤ b ∧ b < b)), dite_true]; omega
      · simp only [dite_eq_right h2]
        simp only [dite_eq_right (by omega : ¬(a ≤ i.val ∧ i.val < b)),
          dite_eq_right (by omega : ¬i.val = b)]

private theorem bubbleRightCircuit_matrix_eq {W : ℕ} (a b : ℕ) (hb : b < W) (hab : a ≤ b) :
    (bubbleRightCircuit a b hb).matrix = permUnitary (wirePerm (cycleRightPerm a b hab hb)) := by
  unfold bubbleRightCircuit
  by_cases h : a < b
  · rw [dite_eq_left h, LineCircuit.matrix_cons, LineLayer.matrix_singleton,
      placed_adj_swapGate_eq_swapUnitary, bubbleRightCircuit_matrix_eq (a + 1) b hb (by omega),
      swapUnitary, permUnitary_wirePerm_mul]
    congr 2; ext i; dsimp only [Equiv.trans_apply, cycleRightPerm, Equiv.coe_fn_mk]
    have haW : a < W := by omega
    have ha1W : a + 1 < W := by omega
    by_cases hia : i.val = a
    · have hi : i = ⟨a, haW⟩ := Fin.ext hia
      subst hi
      rw [dite_eq_right (by dsimp only; omega), dite_eq_right (by dsimp only; omega),
        dite_eq_left (by dsimp only; omega), Equiv.swap_apply_left]
    · by_cases hi1 : i.val = a + 1
      · have hi : i = ⟨a + 1, ha1W⟩ := Fin.ext hi1
        subst hi
        by_cases h1b : a + 1 < b
        · have hne1 : (⟨a + 1 + 1, by omega⟩ : Fin W) ≠ ⟨a, haW⟩ := fun hc => by
            have := congrArg Fin.val hc; dsimp only at this; omega
          have hne2 : (⟨a + 1 + 1, by omega⟩ : Fin W) ≠ ⟨a + 1, ha1W⟩ := fun hc => by
            have := congrArg Fin.val hc; dsimp only at this; omega
          rw [dite_eq_left (by dsimp only; omega), dite_eq_left (by dsimp only; omega),
            Equiv.swap_apply_of_ne_of_ne hne1 hne2]
        · rw [dite_eq_right (by dsimp only; omega), dite_eq_left (by dsimp only; omega),
            dite_eq_right (by dsimp only; omega), dite_eq_left (by dsimp only; omega),
            Equiv.swap_apply_right]
      · by_cases hib : i.val = b
        · have hi : i = ⟨b, hb⟩ := Fin.ext hib
          subst hi
          rw [dite_eq_right (by dsimp only; omega), dite_eq_left rfl,
            dite_eq_right (by dsimp only; omega), dite_eq_left rfl, Equiv.swap_apply_right]
        · by_cases hmid : a + 1 < i.val ∧ i.val < b
          · have hne1 : (⟨i.val + 1, by omega⟩ : Fin W) ≠ ⟨a, haW⟩ := fun hc => by
              have := congrArg Fin.val hc; dsimp only at this; omega
            have hne2 : (⟨i.val + 1, by omega⟩ : Fin W) ≠ ⟨a + 1, ha1W⟩ := fun hc => by
              have := congrArg Fin.val hc; dsimp only at this; omega
            rw [dite_eq_left (by omega), dite_eq_left (by omega),
              Equiv.swap_apply_of_ne_of_ne hne1 hne2]
          · have hne1 : i ≠ ⟨a, haW⟩ := fun hc => hia (congrArg Fin.val hc)
            have hne2 : i ≠ ⟨a + 1, ha1W⟩ := fun hc => hi1 (congrArg Fin.val hc)
            rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
              dite_eq_right (by omega), Equiv.swap_apply_of_ne_of_ne hne1 hne2]
  · rw [dite_eq_right h, LineCircuit.matrix_nil]
    have hperm : Equiv.refl (Fin W) = cycleRightPerm a b hab hb := by
      ext i; dsimp only [Equiv.refl_apply, cycleRightPerm, Equiv.coe_fn_mk]
      rw [dite_eq_right (by omega)]
      by_cases hib : i.val = b
      · rw [dite_eq_left hib]; dsimp only; omega
      · rw [dite_eq_right hib]
    rw [← hperm, permUnitary_wirePerm_refl]
termination_by b - a

theorem matrix_swapPairCircuit {W : ℕ} (a b : ℕ) (hab : a ≤ b) (hb : b < W) :
    (swapPairCircuit a b hb).matrix = swapUnitary ⟨a, by omega⟩ ⟨b, hb⟩ := by
  unfold swapPairCircuit
  by_cases h : a < b
  · rw [dite_eq_left h, LineCircuit.matrix_append, LineCircuit.matrix_adjoint,
      bubbleRightCircuit_matrix_eq a b hb hab,
      bubbleRightCircuit_matrix_eq a (b - 1) (by omega) (by omega),
      permUnitary_wirePerm_symm, permUnitary_wirePerm_mul, swapUnitary]
    congr 2; ext i
    dsimp only [Equiv.trans_apply]
    have haW : a < W := by omega
    by_cases hia : i.val = a
    · have hi : i = ⟨a, haW⟩ := Fin.ext hia
      subst hi
      have hinner : (cycleRightPerm a (b - 1) (by omega) (by omega)).symm ⟨a, haW⟩ =
          ⟨b - 1, by omega⟩ := by
        apply Fin.ext
        dsimp only [cycleRightPerm, Equiv.symm_mk, Equiv.coe_fn_mk]
        rw [dite_eq_right (by omega), dite_eq_left rfl]
      rw [hinner, Equiv.swap_apply_left]
      dsimp only [cycleRightPerm, Equiv.coe_fn_mk]
      rw [dite_eq_left (by omega)]; dsimp only; omega
    · by_cases hib : i.val = b
      · have hi : i = ⟨b, hb⟩ := Fin.ext hib
        subst hi
        have hinner : (cycleRightPerm a (b - 1) (by omega) (by omega)).symm ⟨b, hb⟩ = ⟨b, hb⟩ := by
          apply Fin.ext
          dsimp only [cycleRightPerm, Equiv.symm_mk, Equiv.coe_fn_mk]
          rw [dite_eq_right (by omega), dite_eq_right (by omega)]
        rw [hinner, Equiv.swap_apply_right]
        dsimp only [cycleRightPerm, Equiv.coe_fn_mk]
        rw [dite_eq_right (by omega), dite_eq_left rfl]
      · have hne1 : i ≠ ⟨a, haW⟩ := fun hc => hia (congrArg Fin.val hc)
        have hne2 : i ≠ ⟨b, hb⟩ := fun hc => hib (congrArg Fin.val hc)
        rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
        by_cases hmid : a < i.val ∧ i.val ≤ b - 1
        · have hinner : (cycleRightPerm a (b - 1) (by omega) (by omega)).symm i =
              ⟨i.val - 1, by omega⟩ := by
            apply Fin.ext
            dsimp only [cycleRightPerm, Equiv.symm_mk, Equiv.coe_fn_mk]
            rw [dite_eq_left hmid]
          rw [hinner]
          dsimp only [cycleRightPerm, Equiv.coe_fn_mk]
          rw [dite_eq_left (by omega)]; dsimp only; omega
        · have hinner : (cycleRightPerm a (b - 1) (by omega) (by omega)).symm i = i := by
            apply Fin.ext
            dsimp only [cycleRightPerm, Equiv.symm_mk, Equiv.coe_fn_mk]
            rw [dite_eq_right hmid, dite_eq_right hia]
          rw [hinner]
          dsimp only [cycleRightPerm, Equiv.coe_fn_mk]
          rw [dite_eq_right (by omega), dite_eq_right hib]
  · rw [dite_eq_right h, LineCircuit.matrix_nil]
    have heq : a = b := by omega
    subst heq; simp [swapUnitary, permUnitary_wirePerm_refl]

/-- Symmetric wrapper `swapPairAnyCircuit i j`: implements `swapUnitary i j` in depth
`≤ 2 * |i - j|` with support inside `[min i j, max i j]`. -/
noncomputable def swapPairAnyCircuit {W : ℕ} (i j : Fin W) : LineCircuit W :=
  if i.val ≤ j.val then swapPairCircuit i.val j.val j.isLt
  else swapPairCircuit j.val i.val i.isLt

theorem matrix_swapPairAnyCircuit {W : ℕ} (i j : Fin W) :
    (swapPairAnyCircuit i j).matrix = swapUnitary i j := by
  unfold swapPairAnyCircuit
  split_ifs with h
  · exact matrix_swapPairCircuit i.val j.val h j.isLt
  · rw [matrix_swapPairCircuit j.val i.val (by omega) i.isLt, swapUnitary, Equiv.swap_comm]
    rfl

theorem depth_swapPairAnyCircuit_le {W : ℕ} (i j : Fin W) :
    (swapPairAnyCircuit i j).depth ≤ 2 * (max i.val j.val - min i.val j.val) := by
  unfold swapPairAnyCircuit
  split_ifs with h
  · have := depth_swapPairCircuit_le i.val j.val j.isLt; omega
  · have := depth_swapPairCircuit_le j.val i.val i.isLt; omega

theorem support_swapPairAnyCircuit {W : ℕ} (i j : Fin W) (q : Fin W)
    (hq : q ∈ (swapPairAnyCircuit i j).support) :
    min i.val j.val ≤ q.val ∧ q.val ≤ max i.val j.val := by
  unfold swapPairAnyCircuit at hq
  split_ifs at hq with h
  · have := support_swapPairCircuit i.val j.val j.isLt q hq; omega
  · have := support_swapPairCircuit j.val i.val i.isLt q hq; omega

/-- Implement an arbitrary 2-qubit gate `U` on `(a, b)` with `a < b < W` on a 1D line in depth
`≤ 4 * (b - a)` and support inside `[a, b]`, leaving all intermediate qubits untouched. -/
noncomputable def gateSpanCircuit {W : ℕ} (a b : ℕ) (hab : a < b) (hb : b < W) (U : Gate 2) :
    LineCircuit W :=
  swapPairCircuit a (b - 1) (by omega) ++
    [LineLayer.singleton (.adj ⟨b - 1, by omega⟩ (by dsimp only; omega) U)] ++
    swapPairCircuit a (b - 1) (by omega)

theorem depth_gateSpanCircuit_le {W : ℕ} (a b : ℕ) (hab : a < b) (hb : b < W) (U : Gate 2) :
    (gateSpanCircuit a b hab hb U).depth ≤ 4 * (b - a) := by
  rw [gateSpanCircuit, LineCircuit.depth_append, LineCircuit.depth_append, LineCircuit.depth_cons,
    LineCircuit.depth_nil]
  have h1 := depth_swapPairCircuit_le (W := W) a (b - 1) (by omega)
  omega

theorem support_gateSpanCircuit {W : ℕ} (a b : ℕ) (hab : a < b) (hb : b < W) (U : Gate 2)
    (q : Fin W) (hq : q ∈ (gateSpanCircuit a b hab hb U).support) :
    a ≤ q.val ∧ q.val ≤ b := by
  rw [gateSpanCircuit, LineCircuit.support_append, LineCircuit.support_append,
    Finset.mem_union, Finset.mem_union] at hq
  rcases hq with (hq | hq) | hq
  · have := support_swapPairCircuit a (b - 1) (by omega) q hq; omega
  · rw [LineCircuit.support_cons, LineCircuit.support_nil, Finset.union_empty,
      LineLayer.support_singleton] at hq
    simp only [LineGate.support_adj, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl <;> dsimp only <;> omega
  · have := support_swapPairCircuit a (b - 1) (by omega) q hq; omega

/-- Wire embedding for an ordered pair `a < b < W`. -/
def spanPairEmb {W : ℕ} (a b : ℕ) (hab : a < b) (hb : b < W) : Fin 2 ↪ Fin W where
  toFun i := if i = 0 then ⟨a, by omega⟩ else ⟨b, hb⟩
  inj' i j hij := by
    fin_cases i <;> fin_cases j
    · rfl
    · exfalso; simp at hij; omega
    · exfalso; simp at hij; omega
    · rfl

private theorem spanPairEmb_zero {W : ℕ} (a b : ℕ) (hab : a < b) (hb : b < W) :
    spanPairEmb a b hab hb 0 = ⟨a, by omega⟩ := rfl

private theorem spanPairEmb_one {W : ℕ} (a b : ℕ) (hab : a < b) (hb : b < W) :
    spanPairEmb a b hab hb 1 = ⟨b, hb⟩ := rfl

theorem matrix_gateSpanCircuit {W : ℕ} (a b : ℕ) (hab : a < b) (hb : b < W) (U : Gate 2) :
    (gateSpanCircuit a b hab hb U).matrix = place (spanPairEmb a b hab hb) U := by
  rw [gateSpanCircuit, LineCircuit.matrix_append, LineCircuit.matrix_append,
    LineCircuit.matrix_cons, LineCircuit.matrix_nil, one_mul, LineLayer.matrix_singleton,
    matrix_swapPairCircuit a (b - 1) (by omega) (by omega), swapUnitary]
  apply Subtype.ext; ext y x
  rw [Submonoid.coe_mul, Submonoid.coe_mul, Matrix.mul_apply]
  let σ : Equiv.Perm (Fin W) := Equiv.swap ⟨a, by omega⟩ ⟨b - 1, by omega⟩
  rw [Finset.sum_eq_single (y ∘ σ)]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (x ∘ σ)]
    · rw [permUnitary_apply, permUnitary_apply]
      have h1 : y = wirePerm σ (y ∘ σ) := by funext q; simp [wirePerm_apply, σ]
      have h2 : x ∘ σ = wirePerm σ x := rfl
      rw [ite_eq_left h1, ite_eq_left h2, one_mul, mul_one]
      change (place (LineGate.adjEmb (⟨b - 1, by omega⟩ : Fin W) (by dsimp only; omega)) U :
        Matrix _ _ ℂ) (y ∘ σ) (x ∘ σ) = (place (spanPairEmb a b hab hb) U : Matrix _ _ ℂ) y x
      rw [place_apply, place_apply]
      have hemb : ∀ i : Fin 2,
          σ (LineGate.adjEmb (⟨b - 1, by omega⟩ : Fin W) (by dsimp only; omega) i) =
          spanPairEmb a b hab hb i := by
        intro i; fin_cases i
        · simp [σ, spanPairEmb_zero]
        · change σ (LineGate.adjEmb (⟨b - 1, by omega⟩ : Fin W) (by dsimp only; omega) 1) =
            spanPairEmb a b hab hb 1
          have hne1 : (⟨b - 1 + 1, by omega⟩ : Fin W) ≠ ⟨a, by omega⟩ := by
            intro h; have := congrArg Fin.val h; dsimp only at this; omega
          have hne2 : (⟨b - 1 + 1, by omega⟩ : Fin W) ≠ ⟨b - 1, by omega⟩ := by
            intro h; have := congrArg Fin.val h; dsimp only at this; omega
          simp only [LineGate.adjEmb_one, σ, Equiv.swap_apply_of_ne_of_ne hne1 hne2,
            spanPairEmb_one]
          exact Fin.ext (by dsimp only; omega)
      have hiff : (∀ q, (¬∃ i,
            LineGate.adjEmb (⟨b - 1, by omega⟩ : Fin W) (by dsimp only; omega) i = q) →
            (y ∘ σ) q = (x ∘ σ) q) ↔
          (∀ q, (¬∃ i, spanPairEmb a b hab hb i = q) → y q = x q) := by
        constructor <;> intro h q hnq
        · have := h (σ q) fun ⟨i, hi⟩ => hnq ⟨i, by rw [← hemb i, hi, Equiv.swap_apply_self]⟩
          simpa [σ] using this
        · exact h (σ q) fun ⟨i, hi⟩ => hnq ⟨i, by rw [← hemb i] at hi; exact σ.injective hi⟩
      rw [if_congr hiff rfl rfl]
      split_ifs
      · have hf1 :
            (y ∘ σ) ∘ LineGate.adjEmb (⟨b - 1, by omega⟩ : Fin W) (by dsimp only; omega) =
              y ∘ spanPairEmb a b hab hb :=
          funext fun i => by simp [Function.comp_apply, hemb i]
        have hf2 :
            (x ∘ σ) ∘ LineGate.adjEmb (⟨b - 1, by omega⟩ : Fin W) (by dsimp only; omega) =
              x ∘ spanPairEmb a b hab hb :=
          funext fun i => by simp [Function.comp_apply, hemb i]
        rw [hf1, hf2]
      · rfl
    · intro z _ hz
      have hne : z ≠ wirePerm (Equiv.swap ⟨a, by omega⟩ ⟨b - 1, by omega⟩) x := hz
      rw [permUnitary_apply, ite_eq_right hne, mul_zero]
    · simp
  · intro z _ hz
    rw [permUnitary_apply, ite_eq_right (fun h => hz (by
      funext q; dsimp only [σ]; rw [h, Function.comp_apply, wirePerm_apply,
        Equiv.swap_apply_self])), zero_mul]
  · simp

theorem matrix_gateSpanCircuit_cnot {W : ℕ} (a b : ℕ) (hab : a < b) (hb : b < W) :
    (gateSpanCircuit a b hab hb Gate.cnot).matrix =
      cnotUnitary ⟨a, by omega⟩ ⟨b, hb⟩ (by
        intro h; have := congrArg Fin.val h; dsimp only at this; omega) := by
  rw [matrix_gateSpanCircuit]
  apply Subtype.ext; ext y x
  rw [place_apply, cnotUnitary_apply]
  have hiff : ((∀ q, (¬∃ i, spanPairEmb a b hab hb i = q) → y q = x q) ∧
      (y ∘ spanPairEmb a b hab hb =
        Function.update (x ∘ spanPairEmb a b hab hb) 1
          ((x ∘ spanPairEmb a b hab hb) 1 ^^ (x ∘ spanPairEmb a b hab hb) 0))) ↔
      (y = Function.update x ⟨b, hb⟩ (x ⟨b, hb⟩ ^^ x ⟨a, by omega⟩)) := by
    constructor
    · rintro ⟨hout, hin⟩
      funext q
      by_cases hqb : q = ⟨b, hb⟩
      · subst hqb; simpa [spanPairEmb_zero, spanPairEmb_one] using congrFun hin 1
      · by_cases hqa : q = ⟨a, by omega⟩
        · subst hqa; simp only [Function.update_of_ne hqb]
          simpa [spanPairEmb_zero] using congrFun hin 0
        · simp only [Function.update_of_ne hqb]
          exact hout q fun ⟨i, hi⟩ => by
            fin_cases i
            · exact hqa (by simpa [spanPairEmb_zero] using hi.symm)
            · exact hqb (by simpa [spanPairEmb_one] using hi.symm)
    · intro hy; subst hy
      refine ⟨fun q hnq => ?_, funext fun i => ?_⟩
      · have hqb : q ≠ ⟨b, hb⟩ := fun h => hnq ⟨1, h.symm⟩
        simp [Function.update_of_ne hqb]
      · fin_cases i
        · have hab' : (⟨a, by omega⟩ : Fin W) ≠ ⟨b, hb⟩ := fun h => by
            have := congrArg Fin.val h; dsimp only at this; omega
          simp [spanPairEmb_zero, Function.update_of_ne hab']
        · simp [spanPairEmb_zero, spanPairEmb_one]
  by_cases hc : y = Function.update x ⟨b, hb⟩ (x ⟨b, hb⟩ ^^ x ⟨a, by omega⟩)
  · rw [ite_eq_left hc]
    obtain ⟨hout, hin⟩ := hiff.mpr hc
    rw [ite_eq_left hout, Gate.cnot_apply, ite_eq_left hin]
  · rw [ite_eq_right hc]
    by_cases hout : ∀ q, (¬∃ i, spanPairEmb a b hab hb i = q) → y q = x q
    · rw [ite_eq_left hout, Gate.cnot_apply, ite_eq_right (fun hin => hc (hiff.mp ⟨hout, hin⟩))]
    · rw [ite_eq_right hout]

/-! ### Barenco's 5-Gate 1D Toffoli and General Local 1D Toffoli -/

/-- Barenco's 5-gate Toffoli on 3 contiguous 1D qubits `(0, 1 → 2)` in depth `7` using
`sqrtXGate`. -/
noncomputable def toffoli3LineCircuit : LineCircuit 3 :=
  [ LineLayer.singleton (.adj 1 (by decide) (Gate.controlled sqrtXGate)),
    LineLayer.singleton (.adj 0 (by decide) Gate.cnot),
    LineLayer.singleton (.adj 1 (by decide) (Gate.controlled (star sqrtXGate))),
    LineLayer.singleton (.adj 0 (by decide) Gate.cnot),
    LineLayer.singleton (.adj 0 (by decide) swapGate),
    LineLayer.singleton (.adj 1 (by decide) (Gate.controlled sqrtXGate)),
    LineLayer.singleton (.adj 0 (by decide) swapGate) ]

theorem depth_toffoli3LineCircuit : toffoli3LineCircuit.depth = 7 := by
  rfl

private theorem mul_star_sqrtX : sqrtXGate * star sqrtXGate = 1 :=
  Subtype.ext (Unitary.coe_mul_star_self sqrtXGate)

private theorem star_mul_sqrtX : star sqrtXGate * sqrtXGate = 1 :=
  Subtype.ext (Unitary.coe_star_mul_self sqrtXGate)

theorem matrix_toffoli3LineCircuit :
    toffoli3LineCircuit.matrix = toffoliUnitary (0 : Fin 3) 1 2 (by decide) (by decide) := by
  have heval_ctrl : ∀ (U : Gate 1) (a b : Bool) (v : Qubits 1),
      let ψ : Qubits 3 := WithLp.toLp 2 fun y : Fin 3 → Bool =>
        if y 0 = a ∧ y 1 = b then v.ofLp (fun _ => y 2) else 0
      unitaryEquiv (LineGate.adj (1 : Fin 3) (by decide)
          (Gate.controlled U)).toPlacedGate.matrix ψ =
        WithLp.toLp 2 fun y : Fin 3 → Bool =>
          if y 0 = a ∧ y 1 = b then
            (if b then unitaryEquiv U v else v).ofLp (fun _ => y 2)
          else 0 := by
    intro U a b v ψ
    ext y
    rw [unitaryEquiv_apply, mulVec, dotProduct]
    change ∑ x : Fin 3 → Bool,
      (place (LineGate.adjEmb (1 : Fin 3) (by decide)) (Gate.controlled U) : Matrix _ _ ℂ) y x *
        (if x 0 = a ∧ x 1 = b then v.ofLp (fun _ => x 2) else 0) =
      if y 0 = a ∧ y 1 = b then (if b then unitaryEquiv U v else v).ofLp (fun _ => y 2) else 0
    by_cases hy : y 0 = a ∧ y 1 = b
    · rw [ite_eq_left hy]
      let f : Bool → (Fin 3 → Bool) := fun bit i =>
        if i = 0 then a else if i = 1 then b else bit
      have hsum : ∑ x : Fin 3 → Bool,
          (place (LineGate.adjEmb (1 : Fin 3) (by decide)) (Gate.controlled U) : Matrix _ _ ℂ) y x *
            (if x 0 = a ∧ x 1 = b then v.ofLp (fun _ => x 2) else 0) =
          ∑ bit : Bool,
            (place (LineGate.adjEmb (1 : Fin 3) (by decide)) (Gate.controlled U) : Matrix _ _ ℂ)
              y (f bit) * v.ofLp (fun _ => bit) := by
        rw [Fintype.sum_bool]
        have hsplit : ∑ x : Fin 3 → Bool,
            (place (LineGate.adjEmb (1 : Fin 3) (by decide)) (Gate.controlled U) :
              Matrix _ _ ℂ) y x *
              (if x 0 = a ∧ x 1 = b then v.ofLp (fun _ => x 2) else 0) =
            ∑ x ∈ ({f true, f false} : Finset (Fin 3 → Bool)),
              (place (LineGate.adjEmb (1 : Fin 3) (by decide)) (Gate.controlled U) :
                Matrix _ _ ℂ) y x *
                (if x 0 = a ∧ x 1 = b then v.ofLp (fun _ => x 2) else 0) := by
          refine (Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_).symm
          by_cases hxab : x 0 = a ∧ x 1 = b
          · exfalso; apply hx; simp only [Finset.mem_insert, Finset.mem_singleton]
            cases hx2 : x 2
            · right; funext i; fin_cases i <;> simp [f, hxab.1, hxab.2, hx2]
            · left; funext i; fin_cases i <;> simp [f, hxab.1, hxab.2, hx2]
          · simp [hxab]
        rw [hsplit, Finset.sum_pair (by intro h; have := congrFun h 2; simp [f] at this)]
        simp [f]
      rw [hsum]
      cases b
      · rw [Fintype.sum_bool]
        have hf : ∀ bit : Bool,
            (place (LineGate.adjEmb (1 : Fin 3) (by decide)) (Gate.controlled U) :
              Matrix _ _ ℂ) y (f bit) = if y 2 = bit then 1 else 0 := by
          intro bit
          rw [place_apply, ite_eq_left]
          · rw [Gate.controlled_apply]
            have hf1 : (f bit ∘ LineGate.adjEmb (1 : Fin 3) (by decide)) 0 = false := by
              simp [f]
            have hy1 : (y ∘ LineGate.adjEmb (1 : Fin 3) (by decide)) 0 = false := by
              simp [hy.2]
            simp only [hf1, hy1, Bool.false_eq_true, ↓reduceIte]
            have hiff : ((y ∘ LineGate.adjEmb (1 : Fin 3) (by decide)) 1 =
                (f bit ∘ LineGate.adjEmb (1 : Fin 3) (by decide)) 1) ↔ y 2 = bit := by
              simp [f]
            exact if_congr hiff rfl rfl
          · intro q hq
            fin_cases q
            · simp [hy.1, f]
            · exact absurd ⟨0, rfl⟩ hq
            · exact absurd ⟨1, rfl⟩ hq
        rw [hf true, hf false]; cases y 2 <;> simp
      · simp only [↓reduceIte, unitaryEquiv_apply, mulVec, dotProduct]
        let e : Bool ≃ (Fin 1 → Bool) := (Equiv.funUnique (Fin 1) Bool).symm
        rw [← Fintype.sum_equiv e _ _ (fun _ => rfl)]
        refine Finset.sum_congr rfl fun bit _ => ?_
        congr 1
        rw [place_apply, ite_eq_left]
        · rw [Gate.controlled_apply]
          have hf1 : (f bit ∘ LineGate.adjEmb (1 : Fin 3) (by decide)) 0 = true := by simp [f]
          have hy1 : (y ∘ LineGate.adjEmb (1 : Fin 3) (by decide)) 0 = true := by simp [hy.2]
          simp only [hf1, hy1, ↓reduceIte]
          congr 1
        · intro q hq
          fin_cases q
          · simp [hy.1, f]
          · exact absurd ⟨0, rfl⟩ hq
          · exact absurd ⟨1, rfl⟩ hq
    · rw [ite_eq_right hy]
      refine Finset.sum_eq_zero fun x _ => ?_
      by_cases hx : x 0 = a ∧ x 1 = b
      · rw [place_apply]
        by_cases h0 : ∀ q, (¬∃ i : Fin 2, LineGate.adjEmb (1 : Fin 3) (by decide) i = q) →
            y q = x q
        · have hy0 : y 0 = a := by
            have := h0 0 (fun ⟨i, hi⟩ => by fin_cases i <;> simp at hi)
            rwa [hx.1] at this
          have hy1 : y 1 ≠ b := fun h => hy ⟨hy0, h⟩
          rw [ite_eq_left h0, Gate.controlled_apply]
          have hne : (y ∘ LineGate.adjEmb (1 : Fin 3) (by decide)) 0 ≠
              (x ∘ LineGate.adjEmb (1 : Fin 3) (by decide)) 0 := by
            simp [hx.2, hy1]
          cases hxb : (x ∘ LineGate.adjEmb (1 : Fin 3) (by decide)) 0
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have hyf : (y ∘ LineGate.adjEmb (1 : Fin 3) (by decide)) 0 ≠ false := by rwa [← hxb]
            rw [ite_eq_right hyf, zero_mul]
          · simp only [↓reduceIte]
            have hyt : (y ∘ LineGate.adjEmb (1 : Fin 3) (by decide)) 0 ≠ true :=
              fun h => hne (h.trans hxb.symm)
            rw [ite_eq_right hyt, zero_mul]
        · rw [ite_eq_right h0, zero_mul]
      · simp [hx]
  have heval_cnot01 : ∀ (a b : Bool) (v : Qubits 1),
      let ψ : Qubits 3 := WithLp.toLp 2 fun y : Fin 3 → Bool =>
        if y 0 = a ∧ y 1 = b then v.ofLp (fun _ => y 2) else 0
      unitaryEquiv (LineGate.adj (0 : Fin 3) (by decide) Gate.cnot).toPlacedGate.matrix ψ =
        WithLp.toLp 2 fun y : Fin 3 → Bool =>
          if y 0 = a ∧ y 1 = (b ^^ a) then v.ofLp (fun _ => y 2) else 0 := by
    intro a b v ψ
    ext y
    rw [unitaryEquiv_apply, mulVec, dotProduct]
    let x₀ : Fin 3 → Bool := fun i => if i = 0 then y 0 else if i = 1 then y 1 ^^ y 0 else y 2
    rw [Finset.sum_eq_single x₀]
    · change (place (LineGate.adjEmb (0 : Fin 3) (by decide)) Gate.cnot : Matrix _ _ ℂ) y x₀ *
        (if x₀ 0 = a ∧ x₀ 1 = b then v.ofLp (fun _ => x₀ 2) else 0) =
        if y 0 = a ∧ y 1 = (b ^^ a) then v.ofLp (fun _ => y 2) else 0
      rw [place_apply, ite_eq_left, Gate.cnot_apply, ite_eq_left, one_mul]
      · have hx0 : x₀ 0 = y 0 := rfl
        have hx1 : x₀ 1 = (y 1 ^^ y 0) := by simp [x₀]
        have hx2 : x₀ 2 = y 2 := by simp [x₀]
        rw [hx0, hx1, hx2]
        have hiff : (y 0 = a ∧ (y 1 ^^ y 0) = b) ↔ (y 0 = a ∧ y 1 = (b ^^ a)) := by
          cases y 0 <;> cases y 1 <;> cases a <;> cases b <;> decide
        exact if_congr hiff rfl rfl
      · funext i; fin_cases i <;> simp [x₀]
      · intro q hq; fin_cases q
        · exact absurd ⟨0, rfl⟩ hq
        · exact absurd ⟨1, rfl⟩ hq
        · rfl
    · intro x _ hx
      change (place (LineGate.adjEmb (0 : Fin 3) (by decide)) Gate.cnot : Matrix _ _ ℂ) y x * _ = 0
      rw [place_apply]
      by_cases h2 : ∀ q, (¬∃ i : Fin 2, LineGate.adjEmb (0 : Fin 3) (by decide) i = q) → y q = x q
      · rw [ite_eq_left h2, Gate.cnot_apply, ite_eq_right, zero_mul]
        intro hc; apply hx; funext i; fin_cases i
        · have h0 := congrFun hc 0
          simp only [Function.comp_apply, LineGate.adjEmb_zero,
            Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)] at h0
          simp [x₀, h0]
        · have h0 := congrFun hc 0; have h1 := congrFun hc 1
          simp only [Function.comp_apply, LineGate.adjEmb_zero, LineGate.adjEmb_one,
            Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1), Function.update_self] at h0 h1
          change y 1 = (x 1 ^^ x 0) at h1
          change x 1 = x₀ 1
          simp [x₀, h0, h1]
        · exact (h2 2 fun ⟨i, hi⟩ => by fin_cases i <;> simp at hi).symm
      · rw [ite_eq_right h2, zero_mul]
    · simp
  have heval_swap01 : ∀ (a b : Bool) (v : Qubits 1),
      let ψ : Qubits 3 := WithLp.toLp 2 fun y : Fin 3 → Bool =>
        if y 0 = a ∧ y 1 = b then v.ofLp (fun _ => y 2) else 0
      unitaryEquiv (LineGate.adj (0 : Fin 3) (by decide) swapGate).toPlacedGate.matrix ψ =
        WithLp.toLp 2 fun y : Fin 3 → Bool =>
          if y 0 = b ∧ y 1 = a then v.ofLp (fun _ => y 2) else 0 := by
    intro a b v ψ
    ext y
    rw [unitaryEquiv_apply, mulVec, dotProduct, placed_adj_swapGate_eq_swapUnitary]
    have h01 : (⟨(0 : Fin 3).val + 1, by decide⟩ : Fin 3) = 1 := rfl
    rw [h01]
    let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    rw [Finset.sum_eq_single (y ∘ σ)]
    · rw [swapUnitary_apply, ite_eq_left (by funext q; simp [σ]), one_mul]
      have hiff : ((y ∘ σ) 0 = a ∧ (y ∘ σ) 1 = b) ↔ (y 0 = b ∧ y 1 = a) := by
        simp [σ, and_comm]
      have hs2 : σ 2 = 2 := by decide
      have h2 : (y ∘ σ) 2 = y 2 := by simp [hs2]
      change (if (y ∘ σ) 0 = a ∧ (y ∘ σ) 1 = b then v.ofLp (fun _ => (y ∘ σ) 2) else 0) =
        if y 0 = b ∧ y 1 = a then v.ofLp (fun _ => y 2) else 0
      rw [h2, if_congr hiff rfl rfl]
    · intro x _ hx
      rw [swapUnitary_apply, ite_eq_right (fun h => hx (by
        funext q; dsimp only [σ]; rw [h]
        simp only [Function.comp_apply, Equiv.swap_apply_self])), zero_mul]
    · simp
  apply Subtype.ext; ext y x
  have hvec : unitaryEquiv toffoli3LineCircuit.matrix (ket x) =
      ket (Function.update x 2 (x 2 ^^ (x 0 && x 1))) := by
    have hket : ket x = WithLp.toLp 2 fun z : Fin 3 → Bool =>
        if z 0 = x 0 ∧ z 1 = x 1 then (ket (fun _ : Fin 1 => x 2)).ofLp (fun _ => z 2) else 0 := by
      ext z
      simp only [ket_apply]
      have hiff : (z = x) ↔ (z 0 = x 0 ∧ z 1 = x 1) ∧ ((fun _ : Fin 1 => z 2) = fun _ => x 2) := by
        simp only [funext_iff, Fin.forall_fin_succ, Fin.isValue, Fin.succ_zero_eq_one,
          Fin.succ_one_eq_two, IsEmpty.forall_iff, and_true]
        tauto
      by_cases h1 : z 0 = x 0 ∧ z 1 = x 1
      · by_cases h2 : z 2 = x 2
        · have hzx : z = x := hiff.mpr ⟨h1, funext fun _ => h2⟩
          simp [hzx]
        · have hzx : z ≠ x := fun h => h2 (congrFun h 2)
          have hne : (fun _ : Fin 1 => z 2) ≠ fun _ => x 2 := fun h => h2 (congrFun h 0)
          simp [hzx, h1, hne]
      · have hzx : z ≠ x := fun h => h1 ⟨congrFun h 0, congrFun h 1⟩
        simp [hzx, h1]
    simp only [toffoli3LineCircuit, LineCircuit.matrix_cons, LineCircuit.matrix_nil, one_mul,
      LineLayer.matrix_singleton, unitaryEquiv_mul]
    rw [hket, heval_ctrl, heval_cnot01, heval_ctrl, heval_cnot01, heval_swap01, heval_ctrl,
      heval_swap01]
    have hres :
        (if x 0 then unitaryEquiv sqrtXGate
          (if x 1 ^^ x 0 then unitaryEquiv (star sqrtXGate)
            (if x 1 then unitaryEquiv sqrtXGate (ket fun _ : Fin 1 => x 2)
             else ket fun _ : Fin 1 => x 2)
           else if x 1 then unitaryEquiv sqrtXGate (ket fun _ : Fin 1 => x 2)
                else ket fun _ : Fin 1 => x 2)
         else if x 1 ^^ x 0 then unitaryEquiv (star sqrtXGate)
           (if x 1 then unitaryEquiv sqrtXGate (ket fun _ : Fin 1 => x 2)
            else ket fun _ : Fin 1 => x 2)
          else if x 1 then unitaryEquiv sqrtXGate (ket fun _ : Fin 1 => x 2)
               else ket fun _ : Fin 1 => x 2) =
        ket (fun _ : Fin 1 => x 2 ^^ (x 0 && x 1)) := by
      cases hx0 : x 0 <;> cases hx1 : x 1
      · simp
      · simp only [Bool.false_and, Bool.xor_false, ↓reduceIte, Bool.false_eq_true]
        rw [← unitaryEquiv_mul, star_mul_sqrtX, unitaryEquiv_one]
      · simp only [Bool.false_xor, Bool.and_false, Bool.xor_false, ↓reduceIte,
          Bool.false_eq_true]
        rw [← unitaryEquiv_mul, mul_star_sqrtX, unitaryEquiv_one]
      · simp only [Bool.not_true, Bool.true_and, Bool.xor_true, ↓reduceIte, Bool.false_eq_true]
        rw [← unitaryEquiv_mul, sqrtXGate_mul_self]
        ext z
        rw [unitaryEquiv_apply, mulVec, dotProduct, Finset.sum_eq_single (fun _ : Fin 1 => x 2)]
        · rw [Gate.not_apply, ket_apply, ket_apply, ite_eq_left rfl, mul_one]
        · intro w _ hw; rw [ket_apply, ite_eq_right hw, mul_zero]
        · simp
    have hxor : (x 1 ^^ x 0 ^^ x 0) = x 1 := by cases x 0 <;> cases x 1 <;> decide
    rw [hres, hxor]
    ext z
    simp only [ket_apply]
    change (if z 0 = x 0 ∧ z 1 = x 1 then
        if (fun _ : Fin 1 => z 2) = fun _ => x 2 ^^ (x 0 && x 1) then 1 else 0
      else 0) = _
    by_cases hz : z 0 = x 0 ∧ z 1 = x 1
    · rw [ite_eq_left hz]
      have hiff : ((fun _ : Fin 1 => z 2) = fun _ => x 2 ^^ (x 0 && x 1)) ↔
          z = Function.update x 2 (x 2 ^^ (x 0 && x 1)) := by
        simp only [funext_iff, Fin.forall_fin_succ, Fin.isValue, Fin.succ_zero_eq_one,
          Fin.succ_one_eq_two, IsEmpty.forall_iff, and_true, Function.update_apply]
        simp [hz.1, hz.2]
      exact if_congr hiff rfl rfl
    · rw [ite_eq_right hz]
      have hne : z ≠ Function.update x 2 (x 2 ^^ (x 0 && x 1)) := fun h => hz
        ⟨by simpa using congrFun h 0, by simpa using congrFun h 1⟩
      rw [ite_eq_right hne]
  have hcol := congrArg (fun v : Qubits 3 => v.ofLp y) hvec
  rw [unitaryEquiv_apply, mulVec, dotProduct, Finset.sum_eq_single x] at hcol
  · rw [ket_apply, ite_eq_left rfl, mul_one, ket_apply] at hcol
    rw [hcol, toffoliUnitary_apply]
  · intro w _ hw; rw [ket_apply, ite_eq_right hw, mul_zero]
  · simp

/-- Implement `toffoliUnitary c₁ c₂ t` on any 3 distinct wires inside a contiguous window `[lo, hi]`
in depth `≤ 12 * (hi - lo) + 7` with support inside `[lo, hi]`. -/
noncomputable def localToffoliCircuit {W : ℕ} (lo hi : ℕ) (hspan : lo + 2 ≤ hi) (hhi : hi < W)
    (c₁ c₂ t : Fin W) : LineCircuit W :=
  let s1 := swapPairAnyCircuit c₁ ⟨lo, by omega⟩
  let c₂' := Equiv.swap c₁ ⟨lo, by omega⟩ c₂
  let t' := Equiv.swap c₁ ⟨lo, by omega⟩ t
  let s2 := swapPairAnyCircuit c₂' ⟨lo + 1, by omega⟩
  let t'' := Equiv.swap c₂' ⟨lo + 1, by omega⟩ t'
  let s3 := swapPairAnyCircuit t'' ⟨lo + 2, by omega⟩
  let route := s1 ++ s2 ++ s3
  route ++ toffoli3LineCircuit.shift lo (by omega) ++ route.adjoint

theorem depth_localToffoliCircuit_le {W : ℕ} (lo hi : ℕ) (hspan : lo + 2 ≤ hi) (hhi : hi < W)
    (c₁ c₂ t : Fin W) (hc1 : lo ≤ c₁.val ∧ c₁.val ≤ hi) (hc2 : lo ≤ c₂.val ∧ c₂.val ≤ hi)
    (ht : lo ≤ t.val ∧ t.val ≤ hi) :
    (localToffoliCircuit lo hi hspan hhi c₁ c₂ t).depth ≤ 12 * (hi - lo) + 7 := by
  unfold localToffoliCircuit
  dsimp only
  simp only [LineCircuit.depth_append, LineCircuit.depth_shift, LineCircuit.depth_adjoint,
    depth_toffoli3LineCircuit]
  have h1 := depth_swapPairAnyCircuit_le c₁ ⟨lo, by omega⟩
  have h2 := depth_swapPairAnyCircuit_le (Equiv.swap c₁ ⟨lo, by omega⟩ c₂) ⟨lo + 1, by omega⟩
  have h3 := depth_swapPairAnyCircuit_le
    (Equiv.swap (Equiv.swap c₁ ⟨lo, by omega⟩ c₂) ⟨lo + 1, by omega⟩
      (Equiv.swap c₁ ⟨lo, by omega⟩ t)) ⟨lo + 2, by omega⟩
  have hsw : ∀ a b x : Fin W, lo ≤ a.val → a.val ≤ hi → lo ≤ b.val → b.val ≤ hi →
      lo ≤ x.val → x.val ≤ hi → lo ≤ (Equiv.swap a b x).val ∧ (Equiv.swap a b x).val ≤ hi := by
    intro a b x ha1 ha2 hb1 hb2 hx1 hx2
    by_cases hxa : x = a
    · subst hxa; simp [hb1, hb2]
    · by_cases hxb : x = b
      · subst hxb; simp [ha1, ha2]
      · rw [Equiv.swap_apply_of_ne_of_ne hxa hxb]; exact ⟨hx1, hx2⟩
  have hc2' := hsw c₁ ⟨lo, by omega⟩ c₂ hc1.1 hc1.2 le_rfl (by dsimp only; omega) hc2.1 hc2.2
  have ht' := hsw c₁ ⟨lo, by omega⟩ t hc1.1 hc1.2 le_rfl (by dsimp only; omega) ht.1 ht.2
  have ht'' := hsw _ ⟨lo + 1, by omega⟩ _ hc2'.1 hc2'.2 (by dsimp only; omega)
    (by dsimp only; omega) ht'.1 ht'.2
  dsimp only at h1 h2 h3
  omega

theorem support_localToffoliCircuit {W : ℕ} (lo hi : ℕ) (hspan : lo + 2 ≤ hi) (hhi : hi < W)
    (c₁ c₂ t : Fin W) (hc1 : lo ≤ c₁.val ∧ c₁.val ≤ hi) (hc2 : lo ≤ c₂.val ∧ c₂.val ≤ hi)
    (ht : lo ≤ t.val ∧ t.val ≤ hi) (q : Fin W)
    (hq : q ∈ (localToffoliCircuit lo hi hspan hhi c₁ c₂ t).support) :
    lo ≤ q.val ∧ q.val ≤ hi := by
  have hsw : ∀ a b x : Fin W, lo ≤ a.val → a.val ≤ hi → lo ≤ b.val → b.val ≤ hi →
      lo ≤ x.val → x.val ≤ hi → lo ≤ (Equiv.swap a b x).val ∧ (Equiv.swap a b x).val ≤ hi := by
    intro a b x ha1 ha2 hb1 hb2 hx1 hx2
    by_cases hxa : x = a
    · subst hxa; simp [hb1, hb2]
    · by_cases hxb : x = b
      · subst hxb; simp [ha1, ha2]
      · rw [Equiv.swap_apply_of_ne_of_ne hxa hxb]; exact ⟨hx1, hx2⟩
  have hc2' := hsw c₁ ⟨lo, by omega⟩ c₂ hc1.1 hc1.2 le_rfl (by dsimp only; omega) hc2.1 hc2.2
  have ht' := hsw c₁ ⟨lo, by omega⟩ t hc1.1 hc1.2 le_rfl (by dsimp only; omega) ht.1 ht.2
  have ht'' := hsw _ ⟨lo + 1, by omega⟩ _ hc2'.1 hc2'.2 (by dsimp only; omega)
    (by dsimp only; omega) ht'.1 ht'.2
  unfold localToffoliCircuit at hq
  dsimp only at hq
  simp only [LineCircuit.support_append, LineCircuit.support_adjoint, Finset.mem_union] at hq
  have hroute : ∀ q, q ∈ (swapPairAnyCircuit c₁ ⟨lo, by omega⟩).support ∨
      q ∈ (swapPairAnyCircuit (Equiv.swap c₁ ⟨lo, by omega⟩ c₂) ⟨lo + 1, by omega⟩).support ∨
      q ∈ (swapPairAnyCircuit
        (Equiv.swap (Equiv.swap c₁ ⟨lo, by omega⟩ c₂) ⟨lo + 1, by omega⟩
          (Equiv.swap c₁ ⟨lo, by omega⟩ t)) ⟨lo + 2, by omega⟩).support →
      lo ≤ q.val ∧ q.val ≤ hi := by
    intro q' hq'
    rcases hq' with h1 | h2 | h3
    · have := support_swapPairAnyCircuit _ _ q' h1; dsimp only at this; omega
    · have := support_swapPairAnyCircuit _ _ q' h2; dsimp only at this; omega
    · have := support_swapPairAnyCircuit _ _ q' h3; dsimp only at this; omega
  rcases hq with (((h1 | h2) | h3) | hmid) | ((h1 | h2) | h3)
  · exact hroute q (Or.inl h1)
  · exact hroute q (Or.inr (Or.inl h2))
  · exact hroute q (Or.inr (Or.inr h3))
  · rw [LineCircuit.mem_support_iff] at hmid
    obtain ⟨L, hL, hqL⟩ := hmid
    rw [List.mem_iff_getElem] at hL
    obtain ⟨j, hj, rfl⟩ := hL
    rw [LineCircuit.getElem_shift, LineLayer.support_shift, Finset.mem_map] at hqL
    obtain ⟨q₀, _, rfl⟩ := hqL
    simp only [Cslib.Quantum.blockEmb_apply_val]
    have := q₀.isLt; omega
  · exact hroute q (Or.inl h1)
  · exact hroute q (Or.inr (Or.inl h2))
  · exact hroute q (Or.inr (Or.inr h3))

theorem matrix_localToffoliCircuit {W : ℕ} (lo hi : ℕ) (hspan : lo + 2 ≤ hi) (hhi : hi < W)
    (c₁ c₂ t : Fin W) (h12 : c₁ ≠ c₂) (h1t : c₁ ≠ t) (h2t : c₂ ≠ t) :
    (localToffoliCircuit lo hi hspan hhi c₁ c₂ t).matrix = toffoliUnitary c₁ c₂ t h1t h2t := by
  let p0 : Fin W := ⟨lo, by omega⟩
  let p1 : Fin W := ⟨lo + 1, by omega⟩
  let p2 : Fin W := ⟨lo + 2, by omega⟩
  let σ1 : Equiv.Perm (Fin W) := Equiv.swap c₁ p0
  let σ2 : Equiv.Perm (Fin W) := Equiv.swap (σ1 c₂) p1
  let σ3 : Equiv.Perm (Fin W) := Equiv.swap (σ2 (σ1 t)) p2
  let τ : Equiv.Perm (Fin W) := σ3.trans (σ2.trans σ1)
  have hτ_p0 : τ p0 = c₁ := by
    have h1 : σ1 p0 = c₁ := Equiv.swap_apply_right _ _
    have hne1 : p0 ≠ σ1 c₂ := fun h => h12 (σ1.injective (by rw [← h, Equiv.swap_apply_left]))
    have hne2 : p0 ≠ p1 := fun h => by
      have := congrArg Fin.val h; dsimp only [p0, p1] at this; omega
    have h2 : σ2 p0 = p0 := Equiv.swap_apply_of_ne_of_ne hne1 hne2
    have hne3 : p0 ≠ σ2 (σ1 t) := fun h => by
      have : σ1 t = p0 := σ2.injective (h.symm.trans h2.symm)
      exact h1t (σ1.injective (by rw [this, Equiv.swap_apply_left]))
    have hne4 : p0 ≠ p2 := fun h => by
      have := congrArg Fin.val h; dsimp only [p0, p2] at this; omega
    have h3 : σ3 p0 = p0 := Equiv.swap_apply_of_ne_of_ne hne3 hne4
    simp [τ, h3, h2, h1]
  have hτ_p1 : τ p1 = c₂ := by
    have h2 : σ2 p1 = σ1 c₂ := Equiv.swap_apply_right _ _
    have hne3 : p1 ≠ σ2 (σ1 t) := fun h =>
      h2t (σ1.injective (σ2.injective ((Equiv.swap_apply_left (σ1 c₂) p1).trans h)))
    have hne4 : p1 ≠ p2 := fun h => by
      have := congrArg Fin.val h; dsimp only [p1, p2] at this; omega
    have h3 : σ3 p1 = p1 := Equiv.swap_apply_of_ne_of_ne hne3 hne4
    simp [τ, h3, h2, σ1]
  have hτ_p2 : τ p2 = t := by simp [τ, σ3, σ2, σ1]
  have hroute_mat : (swapPairAnyCircuit c₁ p0 ++ swapPairAnyCircuit (σ1 c₂) p1 ++
      swapPairAnyCircuit (σ2 (σ1 t)) p2).matrix = permUnitary (wirePerm τ) := by
    rw [LineCircuit.matrix_append, LineCircuit.matrix_append, matrix_swapPairAnyCircuit,
      matrix_swapPairAnyCircuit, matrix_swapPairAnyCircuit, swapUnitary, swapUnitary, swapUnitary,
      permUnitary_wirePerm_mul, permUnitary_wirePerm_mul]
  unfold localToffoliCircuit
  dsimp only
  rw [LineCircuit.matrix_append, LineCircuit.matrix_append, LineCircuit.matrix_adjoint, ← mul_assoc]
  change star (swapPairAnyCircuit c₁ p0 ++ swapPairAnyCircuit (σ1 c₂) p1 ++
      swapPairAnyCircuit (σ2 (σ1 t)) p2).matrix *
      (toffoli3LineCircuit.shift lo (by omega)).matrix *
      (swapPairAnyCircuit c₁ p0 ++ swapPairAnyCircuit (σ1 c₂) p1 ++
        swapPairAnyCircuit (σ2 (σ1 t)) p2).matrix = _
  rw [hroute_mat, permUnitary_wirePerm_symm]
  apply Subtype.ext; ext y x
  rw [Submonoid.coe_mul, Submonoid.coe_mul, Matrix.mul_apply]
  rw [Finset.sum_eq_single (wirePerm τ x)]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (wirePerm τ y)]
    · rw [permUnitary_apply, permUnitary_apply,
        ite_eq_left (by funext q; simp [wirePerm_apply]), ite_eq_left rfl, one_mul, mul_one,
        LineCircuit.matrix_shift_apply, matrix_toffoli3LineCircuit, toffoliUnitary_apply,
        toffoliUnitary_apply]
      have he0 : Cslib.Quantum.blockEmb (N := W) lo (by omega : lo + 3 ≤ W) 0 = p0 :=
        Fin.ext (by simp [p0])
      have he1 : Cslib.Quantum.blockEmb (N := W) lo (by omega : lo + 3 ≤ W) 1 = p1 :=
        Fin.ext (by simp [p1]; omega)
      have he2 : Cslib.Quantum.blockEmb (N := W) lo (by omega : lo + 3 ≤ W) 2 = p2 :=
        Fin.ext (by simp [p2]; omega)
      have hiff : (Cslib.Quantum.AgreeOff (Cslib.Quantum.blockEmb lo (by omega : lo + 3 ≤ W))
          (wirePerm τ y) (wirePerm τ x) ∧
          (wirePerm τ y) ∘ Cslib.Quantum.blockEmb lo (by omega : lo + 3 ≤ W) =
            Function.update ((wirePerm τ x) ∘ Cslib.Quantum.blockEmb lo (by omega : lo + 3 ≤ W)) 2
              (((wirePerm τ x) ∘ Cslib.Quantum.blockEmb lo (by omega : lo + 3 ≤ W)) 2 ^^
                (((wirePerm τ x) ∘ Cslib.Quantum.blockEmb lo (by omega : lo + 3 ≤ W)) 0 &&
                 ((wirePerm τ x) ∘ Cslib.Quantum.blockEmb lo (by omega : lo + 3 ≤ W)) 1))) ↔
          y = Function.update x t (x t ^^ (x c₁ && x c₂)) := by
        constructor
        · rintro ⟨hoff, hin⟩
          funext q
          by_cases hqt : q = t
          · subst hqt
            have h2 := congrFun hin 2
            simp only [Function.comp_apply, Function.update_self, wirePerm_apply, he0, he1, he2,
              hτ_p0, hτ_p1, hτ_p2] at h2
            rw [Function.update_self]; exact h2
          · simp only [Function.update_of_ne hqt]
            by_cases hq1 : q = c₁
            · subst hq1
              have h0 := congrFun hin 0
              simp only [Function.comp_apply, Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
                wirePerm_apply, he0, hτ_p0] at h0
              exact h0
            · by_cases hq2 : q = c₂
              · subst hq2
                have h1 := congrFun hin 1
                simp only [Function.comp_apply, Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2),
                  wirePerm_apply, he1, hτ_p1] at h1
                exact h1
              · have := hoff (τ.symm q) fun i hi => by
                  fin_cases i <;> dsimp only at hi
                  · rw [show (⟨0, by decide⟩ : Fin 3) = 0 from rfl, he0] at hi
                    exact hq1 (by rw [← Equiv.apply_symm_apply τ q, ← hi, hτ_p0])
                  · rw [show (⟨1, by decide⟩ : Fin 3) = 1 from rfl, he1] at hi
                    exact hq2 (by rw [← Equiv.apply_symm_apply τ q, ← hi, hτ_p1])
                  · rw [show (⟨2, by decide⟩ : Fin 3) = 2 from rfl, he2] at hi
                    exact hqt (by rw [← Equiv.apply_symm_apply τ q, ← hi, hτ_p2])
                simpa [wirePerm_apply] using this
        · intro hy; subst hy
          refine ⟨fun j hj => ?_, funext fun i => ?_⟩
          · have hnt : τ j ≠ t :=
              fun h => hj 2 (by rw [he2]; exact τ.injective (hτ_p2.trans h.symm))
            simp [wirePerm_apply, Function.update_of_ne hnt]
          · fin_cases i
            · simp [Function.comp_apply, wirePerm_apply, he0, hτ_p0, Function.update_of_ne h1t]
            · simp [Function.comp_apply, wirePerm_apply, he1, hτ_p1, Function.update_of_ne h2t]
            · simp [Function.comp_apply, wirePerm_apply, he0, he1, he2, hτ_p0, hτ_p1, hτ_p2]
      by_cases hc : y = Function.update x t (x t ^^ (x c₁ && x c₂))
      · rw [ite_eq_left hc]
        obtain ⟨hoff, hin⟩ := hiff.mpr hc
        rw [ite_eq_left hoff, ite_eq_left hin]
      · rw [ite_eq_right hc]
        by_cases hoff : Cslib.Quantum.AgreeOff (Cslib.Quantum.blockEmb lo (by omega : lo + 3 ≤ W))
            (wirePerm τ y) (wirePerm τ x)
        · rw [ite_eq_left hoff, ite_eq_right (fun hin => hc (hiff.mp ⟨hoff, hin⟩))]
        · rw [ite_eq_right hoff]
    · intro z _ hz
      rw [permUnitary_apply, ite_eq_right (fun h => hz (by
        funext q; rw [h, wirePerm_apply, wirePerm_apply, Equiv.symm_apply_apply])), zero_mul]
    · simp
  · intro z _ hz
    rw [permUnitary_apply, ite_eq_right hz, mul_zero]
  · simp

end Papers.arxiv_2504_20832
