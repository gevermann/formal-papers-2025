module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avatar Tulsi, "Sandwich test for Quantum
   Phase Estimation", arXiv:2507.23716, https://arxiv.org/abs/2507.23716. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import Papers.arxiv_2507_23716.SandwichTest

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Layered Quantum Circuits, Nearest-Neighbor Locality, and Depth Comparison

This module formalizes the layered circuit depth and 1D nearest-neighbor locality analysis from
Section I (`main.tex:39-67, 85`, Eqs. `TmaxkU`, `tHadamardpre`, `Uldefined`, `tHadamard`) of
Avatar Tulsi, *"Sandwich test for Quantum Phase Estimation"* (`arXiv:2507.23716`), built directly
on `Cslib.Quantum.PlacedGate` and `Cslib.Quantum.Circuit`.

## Main definitions

* `Papers.arxiv_2507_23716.Layer`: a depth-1 layer of placed quantum gates acting on pairwise
  disjoint wires (`main.tex:53-56`).
* `Papers.arxiv_2507_23716.LayeredCircuit`: a sequence of depth-1 layers whose circuit depth
  `T_max` is its number of layers (`main.tex:41-56`).
* `Papers.arxiv_2507_23716.PlacedGateIsLocal`: 1D nearest-neighbor locality of radius `r` on the
  qubit chain `Fin n`.
* `Papers.arxiv_2507_23716.swapPlaced`: adjacent 2-qubit SWAP gate (`IsLocal 1`) on `Fin (n + 1)`.
* `Papers.arxiv_2507_23716.localControlledLayer`,
  `Papers.arxiv_2507_23716.localControlledCircuit`: explicit SWAP-routed 1D-local controlled-`U`
  circuit (`main.tex:58-65`).
* `Papers.arxiv_2507_23716.sandwichLayeredCircuit`: explicit layered circuit implementing
  `S = U^a R_ψ^φ U^b = U^a W R_{0^n}^φ W† U^b` (`main.tex:77, 85, 105`).

## Main results

* `Papers.arxiv_2507_23716.LayeredCircuit.depth_iter` and
  `Papers.arxiv_2507_23716.LayeredCircuit.matrix_iter`:
  `T_max(U^k) = k T_max(U)` (`main.tex:43`, Eq. `TmaxkU`).
* `Papers.arxiv_2507_23716.LayeredCircuit.matrix_eq_prod_layers`:
  `U = ∏_{l=1}^L U_l` where each `U_l` has depth `1` (`main.tex:55`, Eq. `Uldefined`).
* `Papers.arxiv_2507_23716.localControlledCircuit_matrix`,
  `Papers.arxiv_2507_23716.localControlledCircuit_isLocal`, and
  `Papers.arxiv_2507_23716.localControlledCircuit_depth_le`:
  1D-local SWAP routing implements `c-U` with radius `≤ 2` and depth `≤ 3 n T_max(U)`, hence
  `c-U^k` with depth `≤ 3 k n T_max(U)` (`main.tex:51, 58-65`, Eqs. `tHadamardpre`, `tHadamard`).
* `Papers.arxiv_2507_23716.sandwichLayeredCircuit_eval` and
  `Papers.arxiv_2507_23716.sandwichLayeredCircuit_depth`:
  the Sandwich operator `S = U^a R_ψ^φ U^b` is implemented with depth
  `(a + b) T_max(U) + 2 T_max(W) + T_max(R_{0^n}^φ)` using zero controlled-`U^k` (`k > 1`)
  (`main.tex:85`).
-/

public section

namespace Papers.arxiv_2507_23716

open Cslib.Quantum

/-! ### Depth-1 Layers and Layered Circuits (`main.tex:41-56`) -/

/-- A depth-1 layer of quantum gates on `n` qubits whose wire supports are pairwise disjoint, so
all gates in the layer execute in parallel (`main.tex:53-56`, Eq. `Uldefined`). -/
@[ext]
structure Layer (n : ℕ) where
  /-- The list of placed gates executed in parallel in this layer. -/
  gates : List (PlacedGate n)
  /-- Pairwise wire disjointness allowing parallel execution in depth `1`. -/
  disjoint : gates.Pairwise fun g₁ g₂ ↦ Disjoint (Set.range g₁.wires) (Set.range g₂.wires)

namespace Layer

/-- Unitary matrix realized by a single depth-1 layer. -/
noncomputable def matrix {n : ℕ} (L : Layer n) : Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  Circuit.matrix L.gates

/-- The matrix of a layer equals `Circuit.matrix L.gates`. -/
theorem matrix_eq {n : ℕ} (L : Layer n) : L.matrix = Circuit.matrix L.gates := by
  rfl

/-- A single placed gate wrapped as a depth-1 layer. -/
def singleton {n : ℕ} (g : PlacedGate n) : Layer n :=
  ⟨[g], List.pairwise_singleton _ _⟩

/-- The gate list of a singleton layer is `[g]`. -/
@[simp]
theorem singleton_gates {n : ℕ} (g : PlacedGate n) : (Layer.singleton g).gates = [g] := by
  rfl

/-- Unitary matrix of a singleton layer. -/
@[simp]
theorem matrix_singleton {n : ℕ} (g : PlacedGate n) :
    (Layer.singleton g).matrix = g.matrix := by
  simp [Layer.matrix, Layer.singleton, Circuit.matrix_cons, Circuit.matrix_nil]

end Layer

/-- A layered `n`-qubit quantum circuit: a sequence of depth-1 layers (`main.tex:53-56`). -/
abbrev LayeredCircuit (n : ℕ) : Type := List (Layer n)

namespace LayeredCircuit

/-- Circuit depth `T_max(C)`: the number of depth-1 layers (`main.tex:41, 53`). -/
def depth {n : ℕ} (C : LayeredCircuit n) : ℕ := C.length

/-- Depth of a layered circuit equals its list length. -/
theorem depth_eq_length {n : ℕ} (C : LayeredCircuit n) : depth C = C.length := by
  rfl

/-- Flattening a layered circuit into a `Cslib.Quantum.Circuit n`. -/
def toCircuit {n : ℕ} (C : LayeredCircuit n) : Circuit n :=
  (C.map Layer.gates).flatten

/-- Unitary matrix implemented by a layered circuit. -/
noncomputable def matrix {n : ℕ} (C : LayeredCircuit n) :
    Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  Circuit.matrix C.toCircuit

/-- Linear isometric equivalence implemented by a layered circuit. -/
noncomputable def eval {n : ℕ} (C : LayeredCircuit n) : Qubits n ≃ₗᵢ[ℂ] Qubits n :=
  Circuit.eval C.toCircuit

/-- Empty layered circuit has depth `0` and matrix `1`. -/
@[simp]
theorem depth_nil {n : ℕ} : depth ([] : LayeredCircuit n) = 0 := by
  simp [depth]

/-- Empty layered circuit implements the identity matrix. -/
@[simp]
theorem matrix_nil {n : ℕ} : matrix ([] : LayeredCircuit n) = 1 := by
  simp [matrix, toCircuit, Circuit.matrix_nil]

/-- Concatenating two layered circuits adds their depths. -/
theorem depth_append {n : ℕ} (C D : LayeredCircuit n) :
    depth (C ++ D) = depth C + depth D := by
  simp [depth]

/-- Concatenating two layered circuits multiplies their matrices (`C` acts first, then `D`). -/
theorem matrix_append {n : ℕ} (C D : LayeredCircuit n) :
    matrix (C ++ D) = matrix D * matrix C := by
  simp [matrix, toCircuit, List.map_append, List.flatten_append, Circuit.matrix_append]

/-- Layer decomposition identity (`main.tex:55`, Eq. `Uldefined`):
`U = ∏_{l=1}^L U_l`, where each `U_l` is a depth-1 layer. -/
theorem matrix_eq_prod_layers {n : ℕ} (C : LayeredCircuit n) :
    matrix C = (C.reverse.map Layer.matrix).prod := by
  induction C with
  | nil => simp
  | cons L C ih =>
    have hcons : L :: C = [L] ++ C := rfl
    conv_lhs => rw [hcons]
    rw [matrix_append, ih, List.reverse_cons, List.map_append, List.prod_append]
    simp [matrix, toCircuit, Layer.matrix]

/-- Repeating a layered circuit `k` times to implement `U^k` (`main.tex:43`, Eq. `TmaxkU`). -/
def iter {n : ℕ} (k : ℕ) (C : LayeredCircuit n) : LayeredCircuit n :=
  (List.replicate k C).flatten

/-- Depth of `U^k` (`main.tex:43`, Eq. `TmaxkU`): `T_max(U^k) = k T_max(U)`. -/
theorem depth_iter {n : ℕ} (k : ℕ) (C : LayeredCircuit n) :
    depth (iter k C) = k * depth C := by
  induction k with
  | zero => simp [iter, depth]
  | succ k ih =>
    rw [iter, List.replicate_succ, List.flatten_cons, depth_append, ← iter, ih, Nat.succ_mul]
    omega

/-- Unitary matrix of `iter k C` is `C.matrix ^ k`. -/
theorem matrix_iter {n : ℕ} (k : ℕ) (C : LayeredCircuit n) :
    matrix (iter k C) = matrix C ^ k := by
  induction k with
  | zero => simp [iter]
  | succ k ih =>
    rw [iter, List.replicate_succ, List.flatten_cons, matrix_append, ← iter, ih, pow_succ]

/-- Action of `iter k C` on quantum states is `C.eval ^ k`. -/
theorem eval_iter {n : ℕ} (k : ℕ) (C : LayeredCircuit n) :
    eval (iter k C) = eval C ^ k := by
  have heval_eq (D : LayeredCircuit n) : eval D = unitaryEquiv (matrix D) := rfl
  rw [heval_eq, matrix_iter]
  induction k with
  | zero =>
    ext ψ y
    simp [unitaryEquiv_one]
  | succ k ih =>
    ext ψ y
    rw [pow_succ', pow_succ', unitaryEquiv_mul, ← ih]
    rfl

end LayeredCircuit

/-! ### Adjoint / Inverse Layered Circuits (`W†`) -/

/-- Adjoint (inverse) of a placed quantum gate: inverts its unitary on the same wires. -/
noncomputable def invPlacedGate {n : ℕ} (g : PlacedGate n) : PlacedGate n :=
  ⟨g.arity, g.gate⁻¹, g.wires⟩

/-- The matrix of `invPlacedGate g` is `g.matrix⁻¹`. -/
theorem matrix_invPlacedGate {n : ℕ} (g : PlacedGate n) :
    (invPlacedGate g).matrix = g.matrix⁻¹ := by
  change place g.wires g.gate⁻¹ = (place g.wires g.gate)⁻¹
  exact map_inv (place g.wires) g.gate

/-- Adjoint (inverse) of a depth-1 layer (reversing gates and inverting each gate). -/
noncomputable def Layer.inv {n : ℕ} (L : Layer n) : Layer n where
  gates := (L.gates.map invPlacedGate).reverse
  disjoint := by
    rw [List.pairwise_reverse, List.pairwise_map]
    exact L.disjoint.imp fun h ↦ h.symm

/-- The matrix of `L.inv` is `L.matrix⁻¹`. -/
theorem Layer.matrix_inv {n : ℕ} (L : Layer n) : L.inv.matrix = L.matrix⁻¹ := by
  have haux : ∀ gs : List (PlacedGate n),
      Circuit.matrix (gs.map invPlacedGate).reverse = (Circuit.matrix gs)⁻¹ := by
    intro gs
    induction gs with
    | nil => simp [Circuit.matrix_nil]
    | cons g gs ih =>
      rw [List.map_cons, List.reverse_cons, Circuit.matrix_append, Circuit.matrix_cons g gs,
        mul_inv_rev, ← ih, Circuit.matrix_cons, Circuit.matrix_nil, one_mul, matrix_invPlacedGate]
  exact haux L.gates

/-- Adjoint (inverse) of a layered circuit, implementing `W†` with the same depth as `W`. -/
noncomputable def LayeredCircuit.inv {n : ℕ} (C : LayeredCircuit n) : LayeredCircuit n :=
  (C.map Layer.inv).reverse

/-- Inverting a layered circuit preserves its depth. -/
theorem LayeredCircuit.depth_inv {n : ℕ} (C : LayeredCircuit n) :
    LayeredCircuit.depth C.inv = LayeredCircuit.depth C := by
  simp [LayeredCircuit.inv, LayeredCircuit.depth]

/-- Inverting a layered circuit inverts its unitary matrix. -/
theorem LayeredCircuit.matrix_inv {n : ℕ} (C : LayeredCircuit n) :
    LayeredCircuit.matrix C.inv = (LayeredCircuit.matrix C)⁻¹ := by
  induction C with
  | nil => simp [LayeredCircuit.inv]
  | cons L C ih =>
    have hcons : L :: C = [L] ++ C := rfl
    have h1 : LayeredCircuit.matrix [L] = L.matrix := by
      simp [LayeredCircuit.matrix, LayeredCircuit.toCircuit, Layer.matrix]
    have h2 : LayeredCircuit.matrix [L.inv] = L.matrix⁻¹ := by
      rw [LayeredCircuit.matrix, LayeredCircuit.toCircuit, List.map_singleton,
        List.flatten_singleton, ← Layer.matrix_eq, Layer.matrix_inv]
    rw [LayeredCircuit.inv, List.map_cons, List.reverse_cons, LayeredCircuit.matrix_append,
      ← LayeredCircuit.inv, ih, h2]
    conv_rhs => rw [hcons]
    rw [LayeredCircuit.matrix_append, mul_inv_rev, h1]

/-! ### Sandwich Operator Circuit Depth (`main.tex:77, 85, 105`) -/

/-- Layered circuit implementing the Sandwich operator `S = U^a R_ψ^φ U^b = U^a W R_{0^n}^φ W† U^b`
(`main.tex:77, 85, 105`), applying `U^b`, then `W†`, then `R_{0^n}^φ`, then `W`, then `U^a`. -/
noncomputable def sandwichLayeredCircuit {n : ℕ}
    (CU CW CR : LayeredCircuit n) (a b : ℕ) : LayeredCircuit n :=
  LayeredCircuit.iter b CU ++ CW.inv ++ CR ++ CW ++ LayeredCircuit.iter a CU

/-- Exact circuit depth of `sandwichLayeredCircuit` (`main.tex:85`):
`T_max(S) = (a + b) T_max(U) + 2 T_max(W) + T_max(R_{0^n}^φ)`. -/
theorem sandwichLayeredCircuit_depth {n : ℕ}
    (CU CW CR : LayeredCircuit n) (a b : ℕ) :
    LayeredCircuit.depth (sandwichLayeredCircuit CU CW CR a b) =
      (a + b) * LayeredCircuit.depth CU + 2 * LayeredCircuit.depth CW +
        LayeredCircuit.depth CR := by
  simp only [sandwichLayeredCircuit, LayeredCircuit.depth_append, LayeredCircuit.depth_iter,
    LayeredCircuit.depth_inv]
  ring

/-- `sandwichLayeredCircuit` implements the exact Sandwich operator `U^a R_ψ^φ U^b` on `Qubits n`
for `ψ = W |0^n⟩` (`main.tex:77, 105`). -/
theorem sandwichLayeredCircuit_eval {n : ℕ}
    (CU CW CR : LayeredCircuit n) (a b : ℕ) (φ : ℝ)
    (hCR : LayeredCircuit.matrix CR = sprotisMatrix n φ) :
    LayeredCircuit.eval (sandwichLayeredCircuit CU CW CR a b) =
      sandwichPowOp (LayeredCircuit.eval CU) a b
        (unitaryEquiv (LayeredCircuit.matrix CW) (zeroState n))
        (by rw [LinearIsometryEquiv.norm_map, norm_zeroState]) φ := by
  have hmat :
      LayeredCircuit.matrix (sandwichLayeredCircuit CU CW CR a b) =
        LayeredCircuit.matrix CU ^ a *
          (LayeredCircuit.matrix CW * sprotisMatrix n φ * (LayeredCircuit.matrix CW)⁻¹) *
          LayeredCircuit.matrix CU ^ b := by
    simp only [sandwichLayeredCircuit, LayeredCircuit.matrix_append, LayeredCircuit.matrix_iter,
      LayeredCircuit.matrix_inv, hCR, mul_assoc]
  have hpow (k : ℕ) : unitaryEquiv (LayeredCircuit.matrix CU ^ k) =
      LayeredCircuit.eval CU ^ k := by
    rw [← LayeredCircuit.matrix_iter, ← LayeredCircuit.eval_iter]
    rfl
  ext ψ y
  change (unitaryEquiv (LayeredCircuit.matrix (sandwichLayeredCircuit CU CW CR a b)) ψ).ofLp y = _
  rw [hmat, unitaryEquiv_mul, unitaryEquiv_mul, hpow a, hpow b, ← sprotisOp_qubits_eq_conj,
    sandwichPowOp_apply]

/-! ### 1D Nearest-Neighbor Locality and SWAP-Routed Controlled-`U` (`main.tex:57-66`) -/

/-- A placed gate on `Fin n` is 1D-local of radius `r` if all wires it acts on lie within distance
`r` of one another on the chain `0, 1, ..., n - 1` (`main.tex:39, 57-65`). -/
def PlacedGateIsLocal {n : ℕ} (r : ℕ) (g : PlacedGate n) : Prop :=
  ∀ i j : Fin g.arity, (g.wires i : ℕ) ≤ (g.wires j : ℕ) + r

/-- A depth-1 layer is `r`-local if every gate in the layer is `r`-local. -/
def LayerIsLocal {n : ℕ} (r : ℕ) (L : Layer n) : Prop :=
  ∀ g ∈ L.gates, PlacedGateIsLocal r g

/-- A layered circuit is `r`-local if every layer is `r`-local. -/
def LayeredCircuitIsLocal {n : ℕ} (r : ℕ) (C : LayeredCircuit n) : Prop :=
  ∀ L ∈ C, LayerIsLocal r L

/-- Any placed gate on `n ≤ r + 1` qubits is automatically `r`-local. -/
theorem placedGateIsLocal_of_le {n r : ℕ} (h : n ≤ r + 1) (g : PlacedGate n) :
    PlacedGateIsLocal r g := by
  intro i j
  have hi := (g.wires i).isLt
  omega

/-- A singleton layer of an `r`-local gate is `r`-local. -/
theorem layerIsLocal_singleton {n r : ℕ} {g : PlacedGate n} (hg : PlacedGateIsLocal r g) :
    LayerIsLocal r (Layer.singleton g) := by
  intro g' hg'
  simp only [Layer.singleton_gates, List.mem_singleton] at hg'
  exact hg' ▸ hg

/-- A singleton layered circuit of an `r`-local layer is `r`-local. -/
theorem layeredCircuitIsLocal_singleton {n r : ℕ} {L : Layer n} (hL : LayerIsLocal r L) :
    LayeredCircuitIsLocal r [L] := by
  intro L' hL'
  simp only [List.mem_singleton] at hL'
  exact hL' ▸ hL

/-- The 2-qubit SWAP permutation on `Fin 2 → Bool`. -/
private def swapBitPerm : Equiv.Perm (Fin 2 → Bool) :=
  Equiv.swap (fun i : Fin 2 ↦ if i = 0 then true else false)
    (fun i : Fin 2 ↦ if i = 0 then false else true)

private theorem swapBitPerm_apply (x : Fin 2 → Bool) (i : Fin 2) :
    swapBitPerm x i = x (1 - i) := by
  let f01 : Fin 2 → Bool := fun k ↦ if k = 0 then true else false
  let f10 : Fin 2 → Bool := fun k ↦ if k = 0 then false else true
  cases h0 : x 0 <;> cases h1 : x 1
  · have hx : x = fun _ ↦ false := by ext k; fin_cases k <;> simp [h0, h1]
    have hne1 : x ≠ f01 := fun h ↦ by have := congrFun h 0; simp [hx, f01] at this
    have hne2 : x ≠ f10 := fun h ↦ by have := congrFun h 1; simp [hx, f10] at this
    have hsw : swapBitPerm x = x := Equiv.swap_apply_of_ne_of_ne hne1 hne2
    rw [hsw, hx]
  · have hx : x = f10 := by ext k; fin_cases k <;> simp [f10, h0, h1]
    have hsw : swapBitPerm x = f01 := by rw [hx]; exact Equiv.swap_apply_right f01 f10
    rw [hsw, hx]; fin_cases i <;> rfl
  · have hx : x = f01 := by ext k; fin_cases k <;> simp [f01, h0, h1]
    have hsw : swapBitPerm x = f10 := by rw [hx]; exact Equiv.swap_apply_left f01 f10
    rw [hsw, hx]; fin_cases i <;> rfl
  · have hx : x = fun _ ↦ true := by ext k; fin_cases k <;> simp [h0, h1]
    have hne1 : x ≠ f01 := fun h ↦ by have := congrFun h 1; simp [hx, f01] at this
    have hne2 : x ≠ f10 := fun h ↦ by have := congrFun h 0; simp [hx, f10] at this
    have hsw : swapBitPerm x = x := Equiv.swap_apply_of_ne_of_ne hne1 hne2
    rw [hsw, hx]

/-- The 2-qubit SWAP gate (`main.tex:59, 61`). -/
noncomputable def swapGate : Gate 2 :=
  Gate.ofPerm swapBitPerm

/-- Adjacent 2-qubit wire embedding `(i, i + 1)` into `Fin (n + 1)`. -/
def adjWireEmb {n : ℕ} (i : Fin n) : Fin 2 ↪ Fin (n + 1) :=
  ⟨fun k ↦ if k = 0 then i.castSucc else i.succ, by
    intro a b h
    fin_cases a <;> fin_cases b
    · rfl
    · exfalso; have hval := congrArg Fin.val h; simp at hval
    · exfalso; have hval := congrArg Fin.val h; simp at hval
    · rfl⟩

private theorem adjWireEmb_zero {n : ℕ} (i : Fin n) : adjWireEmb i 0 = i.castSucc := rfl
private theorem adjWireEmb_one {n : ℕ} (i : Fin n) : adjWireEmb i 1 = i.succ := rfl

/-- Adjacent 2-qubit SWAP placed on neighboring wires `(i, i + 1)` (`main.tex:59, 61`). -/
noncomputable def swapPlaced {n : ℕ} (i : Fin n) : PlacedGate (n + 1) :=
  ⟨2, swapGate, adjWireEmb i⟩

/-- Every adjacent SWAP gate is 1D nearest-neighbor local (radius `1`). -/
theorem swapPlaced_isLocal {n : ℕ} (i : Fin n) : PlacedGateIsLocal 1 (swapPlaced i) := by
  intro a b
  have hval : ∀ k : Fin 2, ((swapPlaced i).wires k : ℕ) = i.val + k.val := fun k ↦ by
    fin_cases k <;> rfl
  rw [hval a, hval b]
  omega

/-- Unitary permutation matrix induced by a wire permutation `π : Equiv.Perm (Fin m)`. -/
private noncomputable def wirePermMatrix {m : ℕ} (π : Equiv.Perm (Fin m)) :
    Matrix.unitaryGroup (Fin m → Bool) ℂ :=
  Gate.ofPerm
    { toFun x := x ∘ π.symm
      invFun x := x ∘ π
      left_inv x := by ext i; simp
      right_inv x := by ext i; simp }

private theorem wirePermMatrix_apply {m : ℕ} (π : Equiv.Perm (Fin m)) (y x : Fin m → Bool) :
    (wirePermMatrix π : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) y x =
      if y = x ∘ π.symm then 1 else 0 :=
  Gate.ofPerm_apply _ y x

private theorem wirePermMatrix_one {m : ℕ} :
    wirePermMatrix (1 : Equiv.Perm (Fin m)) = 1 := by
  apply Subtype.ext; ext y x
  rw [wirePermMatrix_apply, OneMemClass.coe_one, Matrix.one_apply]
  rfl

private theorem wirePermMatrix_mul {m : ℕ} (π₁ π₂ : Equiv.Perm (Fin m)) :
    wirePermMatrix (π₁ * π₂) = wirePermMatrix π₁ * wirePermMatrix π₂ := by
  apply Subtype.ext; ext y x
  simp only [Submonoid.coe_mul, Matrix.mul_apply, wirePermMatrix_apply]
  rw [Finset.sum_eq_single (x ∘ π₂.symm)]
  · simp only [↓reduceIte, mul_one]
    have heq : (x ∘ ⇑π₂.symm) ∘ ⇑π₁.symm = x ∘ ⇑(π₁ * π₂).symm := by
      ext i; simp [Equiv.Perm.mul_def]
    rw [heq]
  · intro z _ hz
    simp [hz]
  · intro h
    exact absurd (Finset.mem_univ _) h

private theorem wirePermMatrix_inv {m : ℕ} (π : Equiv.Perm (Fin m)) :
    wirePermMatrix π⁻¹ = (wirePermMatrix π)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← wirePermMatrix_mul, inv_mul_cancel, wirePermMatrix_one]

private theorem swapPlaced_matrix_eq_wirePerm {n : ℕ} (i : Fin n) :
    (swapPlaced i).matrix = wirePermMatrix (Equiv.swap i.castSucc i.succ) := by
  apply Subtype.ext; ext y x
  rw [swapPlaced, PlacedGate.matrix_apply, wirePermMatrix_apply]
  dsimp only
  have hsymm : (Equiv.swap i.castSucc i.succ).symm = Equiv.swap i.castSucc i.succ := rfl
  rw [hsymm]
  by_cases h : y = x ∘ Equiv.swap i.castSucc i.succ
  · subst h
    have hoff : ∀ j : Fin (n + 1), (¬∃ k : Fin 2, adjWireEmb i k = j) →
        (x ∘ Equiv.swap i.castSucc i.succ) j = x j := by
      intro j hj
      have hj1 : j ≠ i.castSucc := fun h' ↦ hj ⟨0, h' ▸ adjWireEmb_zero i⟩
      have hj2 : j ≠ i.succ := fun h' ↦ hj ⟨1, h' ▸ adjWireEmb_one i⟩
      simp [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hj1 hj2]
    simp only [↓reduceIte]
    split_ifs with h1
    · rw [swapGate, Gate.ofPerm_apply]
      have hcomp : (x ∘ ⇑(Equiv.swap i.castSucc i.succ)) ∘ ⇑(adjWireEmb i) =
          swapBitPerm (x ∘ ⇑(adjWireEmb i)) := by
        ext k
        rw [swapBitPerm_apply]
        fin_cases k <;> simp [adjWireEmb_zero, adjWireEmb_one]
      simp [hcomp]
    · exact absurd hoff h1
  · simp only [h, ↓reduceIte]
    split_ifs with h1
    · rw [swapGate, Gate.ofPerm_apply]
      have hne : y ∘ ⇑(adjWireEmb i) ≠ swapBitPerm (x ∘ ⇑(adjWireEmb i)) := by
        intro heq
        apply h
        ext j
        by_cases hj1 : j = i.castSucc
        · subst hj1
          have h0 := congrFun heq 0
          rw [swapBitPerm_apply] at h0
          simpa [adjWireEmb_zero, adjWireEmb_one] using h0
        · by_cases hj2 : j = i.succ
          · subst hj2
            have h1' := congrFun heq 1
            rw [swapBitPerm_apply] at h1'
            simpa [adjWireEmb_zero, adjWireEmb_one] using h1'
          · have hnot : ¬∃ k : Fin 2, adjWireEmb i k = j := by
              rintro ⟨k, hk⟩
              fin_cases k
              · exact hj1 (by simpa [adjWireEmb_zero] using hk.symm)
              · exact hj2 (by simpa [adjWireEmb_one] using hk.symm)
            simpa [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hj1 hj2] using h1 j hnot
      simp [hne]
    · rfl

/-- Conjugating a placed gate by a wire permutation `π` relabels its wires by `π`. -/
private theorem wirePermMatrix_conj_placedGate {m : ℕ} (π : Equiv.Perm (Fin m))
    (g : PlacedGate m) :
    wirePermMatrix π * g.matrix * (wirePermMatrix π)⁻¹ =
      (PlacedGate.mk g.arity g.gate (g.wires.trans π.toEmbedding)).matrix := by
  apply Subtype.ext; ext y x
  rw [← wirePermMatrix_inv]
  simp only [Submonoid.coe_mul, Matrix.mul_apply, wirePermMatrix_apply, PlacedGate.matrix_apply]
  have hinner (z : Fin m → Bool) :
      (∑ k : Fin m → Bool,
          (if y = k ∘ ⇑π.symm then (1 : ℂ) else 0) *
            if ∀ j, (¬∃ i, g.wires i = j) → k j = z j then
              (g.gate : Matrix _ _ ℂ) (k ∘ g.wires) (z ∘ g.wires) else 0) =
        if ∀ j, (¬∃ i, g.wires i = j) → y (π j) = z j then
          (g.gate : Matrix _ _ ℂ) ((y ∘ π) ∘ g.wires) (z ∘ g.wires) else 0 := by
    rw [Finset.sum_eq_single (y ∘ π)]
    · have h1 : y = (y ∘ π) ∘ ⇑π.symm := by ext j; simp
      rw [ite_eq_left_of_eq_true _ _ (eq_true h1), one_mul]
      rfl
    · intro k _ hk
      have hne : y ≠ k ∘ ⇑π.symm := by
        intro heq; apply hk; ext j; rw [heq]; simp
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hinner]
  rw [Finset.sum_eq_single (x ∘ π)]
  · have h1 : x ∘ ⇑π⁻¹.symm = x ∘ π := rfl
    simp only [h1, ↓reduceIte, mul_one]
    have hiff :
        (∀ j, (¬∃ i, g.wires i = j) → y (π j) = x (π j)) ↔
          (∀ j, (¬∃ i, (g.wires.trans π.toEmbedding) i = j) → y j = x j) := by
      constructor
      · intro h j hj
        have h' := h (π.symm j) (by rintro ⟨i, hi⟩; exact hj ⟨i, by simp [hi]⟩)
        simpa using h'
      · intro h j hj
        exact h (π j) (by rintro ⟨i, hi⟩; exact hj ⟨i, π.injective (by simpa using hi)⟩)
    split_ifs with hL hR1 hR2
    · rfl
    · exact absurd (hiff.mp hL) hR1
    · exact absurd (hiff.mpr hR2) hL
    · rfl
  · intro z _ hz
    have hne : z ≠ x ∘ ⇑π⁻¹.symm := hz
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Embedding of `g.arity + 1` wires sending `0 ↦ ctrl` and `i.succ ↦ w i`. -/
private def consWireEmb {m k : ℕ} (ctrl : Fin m) (w : Fin k ↪ Fin m)
    (hdisj : ∀ i, w i ≠ ctrl) : Fin (k + 1) ↪ Fin m :=
  ⟨Fin.cases ctrl w, by
    intro a b h
    refine Fin.cases (fun b h ↦ ?_) (fun i b h ↦ ?_) a b h
    · refine Fin.cases (fun _ ↦ rfl) (fun j hj ↦ ?_) b h
      exact absurd hj.symm (hdisj j)
    · refine Fin.cases (fun hi ↦ ?_) (fun j hij ↦ ?_) b h
      · exact absurd hi (hdisj i)
      · exact congrArg Fin.succ (w.injective hij)⟩

/-- Placed controlled gate on `Fin (n + 1)` with control wire `0` and target wires `g.wires i + 1`
equals `controlledUnitary g.matrix`. -/
private theorem controlledPlaced_matrix_eq {n : ℕ} (g : PlacedGate n) :
    (PlacedGate.mk (g.arity + 1) (controlledUnitary g.gate)
      (consWireEmb 0 (g.wires.trans ⟨Fin.succ, Fin.succ_injective n⟩)
        (fun _ ↦ Fin.succ_ne_zero _))).matrix =
      controlledUnitary g.matrix := by
  let w : Fin (g.arity + 1) ↪ Fin (n + 1) :=
    consWireEmb 0 (g.wires.trans ⟨Fin.succ, Fin.succ_injective n⟩) (fun _ ↦ Fin.succ_ne_zero _)
  apply Subtype.ext; ext y x
  change ((PlacedGate.mk (g.arity + 1) (controlledUnitary g.gate) w).matrix : Matrix _ _ ℂ) y x =
    (controlledUnitary g.matrix : Matrix _ _ ℂ) y x
  rw [controlledUnitary_apply, PlacedGate.matrix_apply, PlacedGate.matrix_apply]
  dsimp only
  have hw0 : w 0 = 0 := rfl
  have hws (i : Fin g.arity) : w i.succ = (g.wires i).succ := rfl
  have htail_comp (z : Fin (n + 1) → Bool) :
      Fin.tail (z ∘ w) = Fin.tail z ∘ g.wires := by
    ext i; simp [Fin.tail, hws]
  have hoff_iff :
      (∀ j : Fin (n + 1), (¬∃ i : Fin (g.arity + 1), w i = j) → y j = x j) ↔
        (∀ j : Fin n, (¬∃ i : Fin g.arity, g.wires i = j) → Fin.tail y j = Fin.tail x j) := by
    constructor
    · intro h j hj
      exact h j.succ (by
        rintro ⟨i, hi⟩
        refine Fin.cases ?_ ?_ i hi
        · intro h0; exact Fin.succ_ne_zero j h0.symm
        · intro k hk; exact hj ⟨k, Fin.succ_injective n hk⟩)
    · intro h j hj
      refine Fin.cases ?_ ?_ j hj
      · intro h0; exact absurd ⟨0, hw0⟩ h0
      · intro k hk
        exact h k (by rintro ⟨i, hi⟩; exact hk ⟨i.succ, by simp [hws, hi]⟩)
  by_cases hyx0 : y 0 = x 0
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hyx0)]
    by_cases hoff : ∀ j : Fin n, (¬∃ i : Fin g.arity, g.wires i = j) →
        Fin.tail y j = Fin.tail x j
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (hoff_iff.mpr hoff)), controlledUnitary_apply]
      have h0eq : (y ∘ w) 0 = (x ∘ w) 0 := by simp [hw0, hyx0]
      simp only [h0eq, ↓reduceIte, Function.comp_apply, hw0, htail_comp]
      by_cases hx0 : x 0 = true
      · simp only [hx0, ↓reduceIte]
        rw [ite_eq_left_of_eq_true _ _ (eq_true hoff)]
      · simp only [hx0, Bool.false_eq_true, ↓reduceIte]
        have htail_eq_iff : Fin.tail y ∘ g.wires = Fin.tail x ∘ g.wires ↔
            Fin.tail y = Fin.tail x := by
          constructor
          · intro hc
            ext j
            by_cases hj : ∃ i, g.wires i = j
            · rcases hj with ⟨i, rfl⟩; exact congrFun hc i
            · exact hoff j hj
          · intro h; rw [h]
        by_cases ht : Fin.tail y = Fin.tail x
        · simp [ht]
        · simp [ht, mt htail_eq_iff.mp ht]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h ↦ hoff (hoff_iff.mp h)))]
      by_cases hx0 : x 0 = true
      · simp only [hx0, ↓reduceIte]
        rw [ite_eq_right_of_eq_false _ _ (eq_false hoff)]
      · simp only [hx0, Bool.false_eq_true, ↓reduceIte]
        have hne : Fin.tail y ≠ Fin.tail x := by
          intro heq
          apply hoff
          intro j _; exact congrFun heq j
        simp [hne]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hyx0)]
    by_cases hoff : ∀ j : Fin (n + 1), (¬∃ i : Fin (g.arity + 1), w i = j) → y j = x j
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hoff), controlledUnitary_apply]
      simp only [Function.comp_apply, hw0, hyx0, ↓reduceIte]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hoff)]

/-- Two placed gates on disjoint wire supports commute. -/
private theorem placedGate_matrix_comm {n : ℕ} {g₁ g₂ : PlacedGate n}
    (hdisj : Disjoint (Set.range g₁.wires) (Set.range g₂.wires)) :
    g₁.matrix * g₂.matrix = g₂.matrix * g₁.matrix := by
  have hwire (i₁ : Fin g₁.arity) (i₂ : Fin g₂.arity) : g₁.wires i₁ ≠ g₂.wires i₂ :=
    fun heq ↦ Set.disjoint_left.mp hdisj ⟨i₁, rfl⟩ ⟨i₂, heq.symm⟩
  have hprod (A B : PlacedGate n)
      (hAB : ∀ i₁ i₂, A.wires i₁ ≠ B.wires i₂) (y x : Fin n → Bool) :
      ((A.matrix * B.matrix : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
          Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x =
        if ∀ j, (¬∃ i, A.wires i = j) → (¬∃ i, B.wires i = j) → y j = x j then
          (A.gate : Matrix _ _ ℂ) (y ∘ A.wires) (x ∘ A.wires) *
            (B.gate : Matrix _ _ ℂ) (y ∘ B.wires) (x ∘ B.wires)
        else 0 := by
    classical
    simp only [Submonoid.coe_mul, Matrix.mul_apply, PlacedGate.matrix_apply]
    let z₀ : Fin n → Bool := fun j ↦ if ∃ i, B.wires i = j then y j else x j
    by_cases hoff : ∀ j, (¬∃ i, A.wires i = j) → (¬∃ i, B.wires i = j) → y j = x j
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hoff)]
      rw [Finset.sum_eq_single z₀]
      · have hA : ∀ j, (¬∃ i, A.wires i = j) → y j = z₀ j := by
          intro j hjA
          by_cases hjB : ∃ i, B.wires i = j
          · simp [z₀, hjB]
          · simp [z₀, hjB, hoff j hjA hjB]
        have hB : ∀ j, (¬∃ i, B.wires i = j) → z₀ j = x j := by
          intro j hjB; simp [z₀, hjB]
        have hzA : z₀ ∘ A.wires = x ∘ A.wires := by
          ext i
          have hnotB : ¬∃ k, B.wires k = A.wires i := by
            rintro ⟨k, hk⟩; exact hAB i k hk.symm
          simp [z₀, hnotB]
        have hzB : z₀ ∘ B.wires = y ∘ B.wires := by
          ext i; simp [z₀]
        rw [ite_eq_left_of_eq_true _ _ (eq_true hA), ite_eq_left_of_eq_true _ _ (eq_true hB),
          hzA, hzB]
      · intro z _ hz
        by_cases hA : ∀ j, (¬∃ i, A.wires i = j) → y j = z j
        · by_cases hB : ∀ j, (¬∃ i, B.wires i = j) → z j = x j
          · exfalso
            apply hz
            ext j
            by_cases hjB : ∃ i, B.wires i = j
            · rcases hjB with ⟨i, rfl⟩
              have hnotA : ¬∃ k, A.wires k = B.wires i := by
                rintro ⟨k, hk⟩; exact hAB k i hk
              have := hA (B.wires i) hnotA
              simp [z₀, this]
            · simp [z₀, hjB, hB j hjB]
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hB), mul_zero]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hA), zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hoff)]
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      by_cases hA : ∀ j, (¬∃ i, A.wires i = j) → y j = z j
      · by_cases hB : ∀ j, (¬∃ i, B.wires i = j) → z j = x j
        · exfalso
          exact hoff fun j hjA hjB ↦ (hA j hjA).trans (hB j hjB)
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hB), mul_zero]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hA), zero_mul]
  apply Subtype.ext; ext y x
  rw [hprod g₁ g₂ hwire y x, hprod g₂ g₁ (fun i₂ i₁ h ↦ hwire i₁ i₂ h.symm) y x]
  have hiff :
      (∀ j, (¬∃ i, g₁.wires i = j) → (¬∃ i, g₂.wires i = j) → y j = x j) ↔
        (∀ j, (¬∃ i, g₂.wires i = j) → (¬∃ i, g₁.wires i = j) → y j = x j) :=
    ⟨fun h j h2 h1 ↦ h j h1 h2, fun h j h1 h2 ↦ h j h2 h1⟩
  by_cases hc : ∀ j, (¬∃ i, g₁.wires i = j) → (¬∃ i, g₂.wires i = j) → y j = x j
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hc),
      ite_eq_left_of_eq_true _ _ (eq_true (hiff.mp hc)), mul_comm]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hc),
      ite_eq_right_of_eq_false _ _ (eq_false (fun h ↦ hc (hiff.mpr h)))]

/-- Cyclic wire permutation `ctrlAt n p hp` moving control wire `0` right past wires `1, ..., p`
to position `p`, shifting wires `1..p` left by `1`, and fixing wires `p+1..n`. -/
private def ctrlAt (n : ℕ) : (p : ℕ) → p ≤ n → Equiv.Perm (Fin (n + 1))
  | 0, _ => 1
  | p + 1, hp =>
    Equiv.swap ⟨p, by omega⟩ ⟨p + 1, by omega⟩ * ctrlAt n p (by omega)

private theorem ctrlAt_zero_apply (n : ℕ) (p : ℕ) (hp : p ≤ n) :
    ctrlAt n p hp 0 = ⟨p, by omega⟩ := by
  induction p with
  | zero => rfl
  | succ p ih =>
    simp only [ctrlAt, Equiv.Perm.mul_apply, ih (by omega), Equiv.swap_apply_left]

private theorem ctrlAt_succ_ge_apply (n : ℕ) (p : ℕ) (hp : p ≤ n) (j : Fin n) (hj : p ≤ j.val) :
    ctrlAt n p hp j.succ = j.succ := by
  induction p with
  | zero => rfl
  | succ p ih =>
    simp only [ctrlAt, Equiv.Perm.mul_apply, ih (by omega) (by omega)]
    have hne1 : j.succ ≠ ⟨p, by omega⟩ := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    have hne2 : j.succ ≠ ⟨p + 1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    exact Equiv.swap_apply_of_ne_of_ne hne1 hne2

/-- Minimum wire index of a placed gate (or `0` for arity-0 gates). -/
private def minWire {n : ℕ} (g : PlacedGate n) : ℕ :=
  if h : 0 < g.arity then
    Finset.inf' Finset.univ ⟨⟨0, h⟩, Finset.mem_univ _⟩ (fun i ↦ (g.wires i : ℕ))
  else 0

private theorem minWire_le {n : ℕ} (g : PlacedGate n) (i : Fin g.arity) :
    minWire g ≤ (g.wires i : ℕ) := by
  have h : 0 < g.arity := Fin.pos i
  simp only [minWire, h, ↓reduceDIte]
  exact Finset.inf'_le (fun j ↦ (g.wires j : ℕ)) (Finset.mem_univ i)

private theorem minWire_lt {n : ℕ} (g : PlacedGate n) (h : 0 < g.arity) :
    minWire g < n :=
  lt_of_le_of_lt (minWire_le g ⟨0, h⟩) (g.wires ⟨0, h⟩).isLt

private theorem wire_le_minWire_add {n r : ℕ} {g : PlacedGate n} (hloc : PlacedGateIsLocal r g)
    (i : Fin g.arity) : (g.wires i : ℕ) ≤ minWire g + r := by
  have h : 0 < g.arity := Fin.pos i
  simp only [minWire, h, ↓reduceDIte]
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' ⟨⟨0, h⟩, Finset.mem_univ _⟩
    (fun k : Fin g.arity ↦ (g.wires k : ℕ))
  rw [hj]
  exact hloc i j

/-- Local controlled gate for `g` positioned when the control wire has been swapped to `p`. -/
private noncomputable def placedControlledAt {n : ℕ} (g : PlacedGate n) (p : ℕ) (hp : p ≤ n) :
    PlacedGate (n + 1) :=
  ⟨g.arity + 1, controlledUnitary g.gate,
    (consWireEmb 0 (g.wires.trans ⟨Fin.succ, Fin.succ_injective n⟩)
      (fun _ ↦ Fin.succ_ne_zero _)).trans (ctrlAt n p hp).toEmbedding⟩

private theorem placedControlledAt_isLocal {n p : ℕ} {g : PlacedGate n}
    (hloc : PlacedGateIsLocal 1 g) (hmin : minWire g = p) (hp : p ≤ n) :
    PlacedGateIsLocal 2 (placedControlledAt g p hp) := by
  intro a b
  have hval (k : Fin (g.arity + 1)) :
      p ≤ ((placedControlledAt g p hp).wires k : ℕ) ∧
        ((placedControlledAt g p hp).wires k : ℕ) ≤ p + 2 := by
    refine Fin.cases ?_ ?_ k
    · change p ≤ (ctrlAt n p hp 0 : ℕ) ∧ (ctrlAt n p hp 0 : ℕ) ≤ p + 2
      rw [ctrlAt_zero_apply]
      exact ⟨le_refl p, Nat.le_add_right p 2⟩
    · intro i
      have hi_ge : p ≤ (g.wires i : ℕ) := hmin ▸ minWire_le g i
      have hi_le : (g.wires i : ℕ) ≤ p + 1 := hmin ▸ wire_le_minWire_add hloc i
      change p ≤ (ctrlAt n p hp (g.wires i).succ : ℕ) ∧
        (ctrlAt n p hp (g.wires i).succ : ℕ) ≤ p + 2
      rw [ctrlAt_succ_ge_apply n p hp (g.wires i) hi_ge]
      simp only [Fin.val_succ]
      omega
  have ha := hval a
  have hb := hval b
  omega

/-- Forward SWAP-and-apply sweep across positions `0, ..., m - 1` (`main.tex:59-60`). -/
private noncomputable def forwardSweep {n : ℕ} (gs : List (PlacedGate n)) :
    (m : ℕ) → m ≤ n → LayeredCircuit (n + 1)
  | 0, _ => []
  | m + 1, hm =>
    forwardSweep gs m (by omega) ++
      ((gs.filter fun g ↦ minWire g = m).map fun g ↦
        Layer.singleton (placedControlledAt g m (by omega))) ++
      [Layer.singleton (swapPlaced ⟨m, hm⟩)]

/-- Backward SWAP sweep returning the control wire from position `m` to `0` (`main.tex:61`). -/
private noncomputable def backwardSweep (n : ℕ) : (m : ℕ) → m ≤ n → LayeredCircuit (n + 1)
  | 0, _ => []
  | m + 1, hm =>
    Layer.singleton (swapPlaced ⟨m, hm⟩) :: backwardSweep n m (by omega)

/-- Explicit 1D-local SWAP-routed circuit implementing `c-U_l` for a single depth-1 local layer
`L` (`main.tex:58-63`). -/
noncomputable def localControlledLayer {n : ℕ} (L : Layer n) : LayeredCircuit (n + 1) :=
  forwardSweep L.gates n (le_refl n) ++ backwardSweep n n (le_refl n)

/-- Explicit 1D-local SWAP-routed circuit implementing `c-U` for a layered local circuit `C`
(`main.tex:58-65`). -/
noncomputable def localControlledCircuit {n : ℕ} (C : LayeredCircuit n) : LayeredCircuit (n + 1) :=
  (C.map localControlledLayer).flatten

private theorem backwardSweep_matrix (n : ℕ) (m : ℕ) (hm : m ≤ n) :
    LayeredCircuit.matrix (backwardSweep n m hm) = (wirePermMatrix (ctrlAt n m hm))⁻¹ := by
  induction m with
  | zero =>
    simp [backwardSweep, ctrlAt, wirePermMatrix_one]
  | succ m ih =>
    have hcons : backwardSweep n (m + 1) hm =
        [Layer.singleton (swapPlaced ⟨m, hm⟩)] ++ backwardSweep n m (by omega) := rfl
    rw [hcons, LayeredCircuit.matrix_append, ih (by omega)]
    have hs : LayeredCircuit.matrix [Layer.singleton (swapPlaced ⟨m, hm⟩)] =
        wirePermMatrix (Equiv.swap ⟨m, by omega⟩ ⟨m + 1, by omega⟩) := by
      simpa [LayeredCircuit.matrix, LayeredCircuit.toCircuit, Circuit.matrix_cons,
        Circuit.matrix_nil] using swapPlaced_matrix_eq_wirePerm ⟨m, hm⟩
    rw [hs, ctrlAt, wirePermMatrix_mul, mul_inv_rev]
    have hinv_swap :
        (wirePermMatrix (Equiv.swap (⟨m, by omega⟩ : Fin (n + 1)) ⟨m + 1, by omega⟩))⁻¹ =
          wirePermMatrix (Equiv.swap (⟨m, by omega⟩ : Fin (n + 1)) ⟨m + 1, by omega⟩) := by
      rw [← wirePermMatrix_inv]
      rfl
    rw [hinv_swap]

private theorem circuit_matrix_filter_or_of_comm {n : ℕ} (P Q : PlacedGate n → Bool)
    (hdisj : ∀ g, P g = true → Q g = true → False) :
    ∀ gs : List (PlacedGate n),
      (gs.Pairwise fun a b ↦ a.matrix * b.matrix = b.matrix * a.matrix) →
      Circuit.matrix (gs.filter fun g ↦ P g || Q g) =
        Circuit.matrix (gs.filter Q) * Circuit.matrix (gs.filter P)
  | [], _ => by simp [Circuit.matrix_nil]
  | g :: gs, hpair => by
    rcases List.pairwise_cons.mp hpair with ⟨hg, hgs⟩
    have ih := circuit_matrix_filter_or_of_comm P Q hdisj gs hgs
    have hcomm_filter (R : PlacedGate n → Bool) :
        Circuit.matrix (gs.filter R) * g.matrix = g.matrix * Circuit.matrix (gs.filter R) := by
      have hcomm_all : ∀ xs : List (PlacedGate n),
          (∀ x ∈ xs, g.matrix * x.matrix = x.matrix * g.matrix) →
          Circuit.matrix xs * g.matrix = g.matrix * Circuit.matrix xs := by
        intro xs hxs
        induction xs with
        | nil => simp [Circuit.matrix_nil]
        | cons x xs ihx =>
          rw [Circuit.matrix_cons, mul_assoc, ← hxs x List.mem_cons_self,
            ← mul_assoc, ihx (fun y hy ↦ hxs y (List.mem_cons_of_mem x hy)), mul_assoc]
      exact hcomm_all (gs.filter R) fun x hx ↦ hg x (List.mem_of_mem_filter hx)
    by_cases hP : P g = true
    · have hQ : Q g = false := by
        cases hq : Q g
        · rfl
        · exfalso; exact hdisj g hP hq
      simp only [List.filter_cons, hP, hQ, Bool.true_or, ↓reduceIte, Bool.false_eq_true,
        Circuit.matrix_cons, ih, mul_assoc]
    · have hPf : P g = false := Bool.eq_false_iff.mpr hP
      by_cases hQ : Q g = true
      · simp only [List.filter_cons, hPf, hQ, Bool.false_or, ↓reduceIte, Bool.false_eq_true,
          Circuit.matrix_cons, ih]
        rw [mul_assoc, hcomm_filter P, ← mul_assoc]
      · have hQf : Q g = false := Bool.eq_false_iff.mpr hQ
        simp only [List.filter_cons, hPf, hQf, Bool.false_or, Bool.false_eq_true, ↓reduceIte, ih]

private theorem forwardSweep_matrix {n : ℕ} (gs : List (PlacedGate n))
    (hcomm : gs.Pairwise fun a b ↦ a.matrix * b.matrix = b.matrix * a.matrix)
    (m : ℕ) (hm : m ≤ n) :
    LayeredCircuit.matrix (forwardSweep gs m hm) =
      wirePermMatrix (ctrlAt n m hm) *
        controlledUnitary (Circuit.matrix (gs.filter fun g ↦ decide (minWire g < m))) := by
  have hsingle (p : ℕ) (hp : p ≤ n) (hs : List (PlacedGate n)) :
      LayeredCircuit.matrix (hs.map fun g ↦ Layer.singleton (placedControlledAt g p hp)) =
        wirePermMatrix (ctrlAt n p hp) * controlledUnitary (Circuit.matrix hs) *
          (wirePermMatrix (ctrlAt n p hp))⁻¹ := by
    induction hs with
    | nil => simp [Circuit.matrix_nil]
    | cons g hs ih =>
      have hcons :
          (g :: hs).map (fun g ↦ Layer.singleton (placedControlledAt g p hp)) =
            [Layer.singleton (placedControlledAt g p hp)] ++
              hs.map (fun g ↦ Layer.singleton (placedControlledAt g p hp)) := rfl
      rw [hcons, LayeredCircuit.matrix_append, ih, Circuit.matrix_cons, controlledUnitary_mul]
      have h1 : LayeredCircuit.matrix [Layer.singleton (placedControlledAt g p hp)] =
          wirePermMatrix (ctrlAt n p hp) * controlledUnitary g.matrix *
            (wirePermMatrix (ctrlAt n p hp))⁻¹ := by
        have hconj := wirePermMatrix_conj_placedGate (ctrlAt n p hp)
          (PlacedGate.mk (g.arity + 1) (controlledUnitary g.gate)
            (consWireEmb 0 (g.wires.trans ⟨Fin.succ, Fin.succ_injective n⟩)
              (fun i ↦ Fin.succ_ne_zero _)))
        rw [controlledPlaced_matrix_eq] at hconj
        simpa [LayeredCircuit.matrix, LayeredCircuit.toCircuit, Circuit.matrix_cons,
          Circuit.matrix_nil, placedControlledAt] using hconj.symm
      rw [h1]
      simp only [mul_assoc, inv_mul_cancel_left]
  induction m with
  | zero =>
    simp [forwardSweep, ctrlAt, wirePermMatrix_one, Circuit.matrix_nil]
  | succ m ih =>
    rw [forwardSweep, LayeredCircuit.matrix_append, LayeredCircuit.matrix_append, ih (by omega)]
    have hsw : LayeredCircuit.matrix [Layer.singleton (swapPlaced ⟨m, hm⟩)] =
        wirePermMatrix (Equiv.swap ⟨m, by omega⟩ ⟨m + 1, by omega⟩) := by
      simpa [LayeredCircuit.matrix, LayeredCircuit.toCircuit, Circuit.matrix_cons,
        Circuit.matrix_nil] using swapPlaced_matrix_eq_wirePerm ⟨m, hm⟩
    have hfilt :
        gs.filter (fun g ↦ decide (minWire g < m + 1)) =
          gs.filter (fun g ↦ decide (minWire g < m) || decide (minWire g = m)) := by
      refine List.filter_congr fun g _ ↦ ?_
      by_cases h1 : minWire g < m
      · have h2 : minWire g < m + 1 := by omega
        simp [h1, h2]
      · by_cases h2 : minWire g = m
        · simp [h2]
        · have h3 : ¬minWire g < m + 1 := by omega
          simp [h1, h2, h3]
    have hpart := circuit_matrix_filter_or_of_comm
      (fun g ↦ decide (minWire g < m)) (fun g ↦ decide (minWire g = m))
      (fun g h1 h2 ↦ by simp at h1 h2; omega) gs hcomm
    rw [hsw, hsingle m (by omega), ctrlAt, wirePermMatrix_mul, hfilt, hpart, controlledUnitary_mul]
    simp only [mul_assoc, inv_mul_cancel_left]

/-- Correctness of the SWAP-routed local controlled layer (`main.tex:58-63`):
for any depth-1 layer `L` whose gates act on at least `1` wire, `localControlledLayer L`
implements `controlledUnitary L.matrix`. -/
theorem localControlledLayer_matrix {n : ℕ} (L : Layer n)
    (harity : ∀ g ∈ L.gates, 0 < g.arity) :
    LayeredCircuit.matrix (localControlledLayer L) = controlledUnitary L.matrix := by
  have hcomm : L.gates.Pairwise fun a b ↦ a.matrix * b.matrix = b.matrix * a.matrix :=
    L.disjoint.imp fun h ↦ placedGate_matrix_comm h
  rw [localControlledLayer, LayeredCircuit.matrix_append, backwardSweep_matrix,
    forwardSweep_matrix L.gates hcomm n (le_refl n), inv_mul_cancel_left]
  have hall : L.gates.filter (fun g ↦ decide (minWire g < n)) = L.gates := by
    rw [List.filter_eq_self]
    intro g hg
    simpa using minWire_lt g (harity g hg)
  rw [hall]
  rfl

/-- Locality of `localControlledLayer L` (`main.tex:58-63`):
if every gate of `L` is 1D nearest-neighbor local (radius `1`), then every gate of
`localControlledLayer L` is 1D-local of radius `≤ 2` (with all SWAPs of radius `1`). -/
theorem localControlledLayer_isLocal {n : ℕ} (L : Layer n) (hloc : LayerIsLocal 1 L) :
    LayeredCircuitIsLocal 2 (localControlledLayer L) := by
  have hback : ∀ m (hm : m ≤ n), LayeredCircuitIsLocal 2 (backwardSweep n m hm) := by
    intro m hm
    induction m with
    | zero => intro _ h; cases h
    | succ m ih =>
      intro L' hL'
      simp only [backwardSweep, List.mem_cons] at hL'
      rcases hL' with rfl | hL'
      · intro g hg
        simp only [Layer.singleton, List.mem_singleton] at hg
        subst hg
        intro a b
        have h1 := swapPlaced_isLocal ⟨m, hm⟩ a b
        omega
      · exact ih (by omega) L' hL'
  have hfwd : ∀ m (hm : m ≤ n), LayeredCircuitIsLocal 2 (forwardSweep L.gates m hm) := by
    intro m hm
    induction m with
    | zero => intro _ h; cases h
    | succ m ih =>
      intro L' hL'
      simp only [forwardSweep, List.mem_append, List.mem_map, List.mem_filter,
        List.mem_singleton] at hL'
      rcases hL' with (hL' | ⟨g, ⟨hg_mem, hg_min⟩, rfl⟩) | rfl
      · exact ih (by omega) L' hL'
      · intro g' hg'
        simp only [Layer.singleton, List.mem_singleton] at hg'
        subst hg'
        exact placedControlledAt_isLocal (hloc g hg_mem) (of_decide_eq_true hg_min) (by omega)
      · intro g' hg'
        simp only [Layer.singleton, List.mem_singleton] at hg'
        subst hg'
        intro a b
        have h1 := swapPlaced_isLocal ⟨m, hm⟩ a b
        omega
  intro L' hL'
  simp only [localControlledLayer, List.mem_append] at hL'
  rcases hL' with hL' | hL'
  · exact hfwd n (le_refl n) L' hL'
  · exact hback n (le_refl n) L' hL'

/-- Depth bound of `localControlledLayer L` (`main.tex:63`):
a single local depth-1 layer on `n` qubits compiles to a 1D-local controlled circuit of depth
at most `3 * n` (`O(n)`). -/
theorem localControlledLayer_depth_le {n : ℕ} (L : Layer n)
    (harity : ∀ g ∈ L.gates, 0 < g.arity) :
    LayeredCircuit.depth (localControlledLayer L) ≤ 3 * n := by
  have hback : ∀ m (hm : m ≤ n), LayeredCircuit.depth (backwardSweep n m hm) = m := by
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [backwardSweep, LayeredCircuit.depth_eq_length, List.length_cons,
        ← LayeredCircuit.depth_eq_length, ih (by omega)]
  have hfwd : ∀ m (hm : m ≤ n),
      LayeredCircuit.depth (forwardSweep L.gates m hm) =
        m + (L.gates.filter fun g ↦ decide (minWire g < m)).length := by
    intro m hm
    induction m with
    | zero => simp [forwardSweep, LayeredCircuit.depth]
    | succ m ih =>
      rw [forwardSweep, LayeredCircuit.depth_append, LayeredCircuit.depth_append, ih (by omega)]
      simp only [LayeredCircuit.depth, List.length_map, List.length_singleton]
      have hlen :
          (L.gates.filter fun g ↦ decide (minWire g < m + 1)).length =
            (L.gates.filter fun g ↦ decide (minWire g < m)).length +
              (L.gates.filter fun g ↦ decide (minWire g = m)).length := by
        have haux : ∀ xs : List (PlacedGate n),
            (xs.filter fun g ↦ decide (minWire g < m + 1)).length =
              (xs.filter fun g ↦ decide (minWire g < m)).length +
                (xs.filter fun g ↦ decide (minWire g = m)).length := by
          intro xs
          induction xs with
          | nil => simp
          | cons g xs ihx =>
            by_cases h1 : minWire g < m
            · have h2 : minWire g < m + 1 := by omega
              have h3 : minWire g ≠ m := by omega
              simp only [List.filter_cons, decide_eq_true_eq, h1, h2, h3, ↓reduceIte,
                List.length_cons, ihx]
              omega
            · by_cases h2 : minWire g = m
              · simp only [List.filter_cons, h2, Nat.lt_succ_self, lt_irrefl, decide_true,
                  decide_false, Bool.false_eq_true, ↓reduceIte, List.length_cons, ihx]
                omega
              · have h3 : ¬minWire g < m + 1 := by omega
                simp only [List.filter_cons, decide_eq_true_eq, h1, h2, h3, ↓reduceIte, ihx]
        exact haux L.gates
      omega
  have hlen_le : L.gates.length ≤ n := by
    let f : Fin L.gates.length → Fin n := fun i ↦
      (L.gates[i]).wires ⟨0, harity L.gates[i] (List.getElem_mem i.isLt)⟩
    have hf_inj : Function.Injective f := by
      intro i j hij
      by_contra hne
      have hdisj_ij : Disjoint (Set.range (L.gates[i]).wires) (Set.range (L.gates[j]).wires) := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · exact List.pairwise_iff_getElem.mp L.disjoint i.val j.val i.isLt j.isLt hlt
        · exact (List.pairwise_iff_getElem.mp L.disjoint j.val i.val j.isLt i.isLt hgt).symm
      exact Set.disjoint_left.mp hdisj_ij ⟨⟨0, _⟩, rfl⟩ ⟨⟨0, _⟩, hij.symm⟩
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hf_inj
  rw [localControlledLayer, LayeredCircuit.depth_append, hfwd n (le_refl n), hback n (le_refl n)]
  have hfilt_le : (L.gates.filter fun g ↦ decide (minWire g < n)).length ≤ L.gates.length :=
    List.length_filter_le _ _
  omega

/-- Correctness of `localControlledCircuit C` (`main.tex:58-65`):
for any layered circuit `C` whose gates act on at least `1` wire, `localControlledCircuit C`
implements `controlledUnitary C.matrix`. -/
theorem localControlledCircuit_matrix {n : ℕ} (C : LayeredCircuit n)
    (harity : ∀ L ∈ C, ∀ g ∈ L.gates, 0 < g.arity) :
    LayeredCircuit.matrix (localControlledCircuit C) =
      controlledUnitary (LayeredCircuit.matrix C) := by
  induction C with
  | nil => simp [localControlledCircuit]
  | cons L C ih =>
    have hcons : L :: C = [L] ++ C := rfl
    rw [localControlledCircuit, List.map_cons, List.flatten_cons, LayeredCircuit.matrix_append,
      ← localControlledCircuit, ih (fun L' hL' ↦ harity L' (List.mem_cons_of_mem L hL')),
      localControlledLayer_matrix L (harity L List.mem_cons_self), ← controlledUnitary_mul]
    congr 1
    rw [hcons, LayeredCircuit.matrix_append]
    simp [LayeredCircuit.matrix, LayeredCircuit.toCircuit, Layer.matrix]

/-- Locality of `localControlledCircuit C` (`main.tex:58-65`):
if every gate of `C` is 1D nearest-neighbor local (radius `1`), then every gate of
`localControlledCircuit C` is 1D-local of radius `≤ 2`. -/
theorem localControlledCircuit_isLocal {n : ℕ} (C : LayeredCircuit n)
    (hloc : LayeredCircuitIsLocal 1 C) :
    LayeredCircuitIsLocal 2 (localControlledCircuit C) := by
  intro L' hL'
  simp only [localControlledCircuit, List.mem_flatten, List.mem_map] at hL'
  rcases hL' with ⟨ls, ⟨L, hL_mem, rfl⟩, hL'_mem⟩
  exact localControlledLayer_isLocal L (hloc L hL_mem) L' hL'_mem

/-- Depth bound for 1D-local controlled-`U` (`main.tex:63-65`):
`T_max(c-U) ≤ 3 n T_max(U) = O(n) T_max(U)`. -/
theorem localControlledCircuit_depth_le {n : ℕ} (C : LayeredCircuit n)
    (harity : ∀ L ∈ C, ∀ g ∈ L.gates, 0 < g.arity) :
    LayeredCircuit.depth (localControlledCircuit C) ≤ 3 * n * LayeredCircuit.depth C := by
  induction C with
  | nil => simp [localControlledCircuit]
  | cons L C ih =>
    rw [localControlledCircuit, List.map_cons, List.flatten_cons, LayeredCircuit.depth_append,
      ← localControlledCircuit]
    have hL := localControlledLayer_depth_le L (harity L List.mem_cons_self)
    have hC := ih (fun L' hL' ↦ harity L' (List.mem_cons_of_mem L hL'))
    simp only [LayeredCircuit.depth, List.length_cons] at hL hC ⊢
    nlinarith

/-- Hadamard test controlled-`U^k` local depth bound (`main.tex:51, 65`, Eqs. `tHadamardpre`,
`tHadamard`): repeating `localControlledCircuit C` `k` times implements `c-(U^k)` with 1D-local
depth at most `3 k n T_max(U) = O(k n) T_max(U)`. -/
theorem hadamardTest_controlledPow_depth_le {n : ℕ} (C : LayeredCircuit n) (k : ℕ)
    (harity : ∀ L ∈ C, ∀ g ∈ L.gates, 0 < g.arity) :
    LayeredCircuit.matrix (LayeredCircuit.iter k (localControlledCircuit C)) =
        controlledUnitary (LayeredCircuit.matrix C ^ k) ∧
      LayeredCircuit.depth (LayeredCircuit.iter k (localControlledCircuit C)) ≤
        3 * k * n * LayeredCircuit.depth C := by
  constructor
  · rw [LayeredCircuit.matrix_iter, localControlledCircuit_matrix C harity, controlledUnitary_pow]
  · rw [LayeredCircuit.depth_iter]
    have h := localControlledCircuit_depth_le C harity
    nlinarith

end Papers.arxiv_2507_23716

end
