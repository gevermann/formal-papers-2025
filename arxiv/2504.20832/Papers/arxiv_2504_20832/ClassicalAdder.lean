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

public import Papers.arxiv_2504_20832.DynamicAdder
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Wire Reversal and `4n`-Qubit Logarithmic-Depth Classical-Constant Adders

This module proves wire-reversal conjugation of 1D dynamic circuits (`DynamicLineCircuit.rev`),
constructs the depth-`≤ 8` intra-block reversal circuit (`blockRev4Circuit`), and builds the
`4n`-qubit logarithmic-depth 1D dynamic circuits adding a classical constant `c : ZMod (2 ^ n)`
in both LSB-first (`classicalAddDynamicCircuit`) and MSB-first (`classicalAddMSBDynamicCircuit`)
register orders for **Theorem 1.2** (`thm_QFT_1D`, `arXiv:2504.20832`).

## Main definitions

* `LineGate.rev`, `LineLayer.rev`, `DynamicLineCircuit.rev`: wire reversal of 1D dynamic circuits.
* `blockRev4WirePerm`, `blockRev4Circuit`: intra-block 4-qubit wire reversal in depth `≤ 8`.
* `layout4nEquiv`, `classicalAddAncSet`, `addConstPerm`, `addConstLSBOn4n`, `addConstMSBOn4n`:
  `4n`-qubit register layout and exact classical-constant addition unitaries.
* `classicalAddDynamicCircuit`, `classicalAddMSBDynamicCircuit`: logarithmic-depth `4n`-qubit
  dynamic circuits for LSB-first and MSB-first modular addition by `c`.

## Main results

* `DynamicLineCircuit.depth_rev`, `DynamicLineCircuit.applyChannelExt_rev`,
  `DynamicLineCircuit.implementsUnitary_rev`: exact depth and channel conjugation under wire
  reversal.
* `classicalAddDynamicCircuit_depth_le`, `classicalAddDynamicCircuit_implementsUnitary`,
  `classicalAddMSBDynamicCircuit_depth_le`, `classicalAddMSBDynamicCircuit_implementsUnitary`.
-/

public section

namespace Papers.arxiv_2504_20832

open Matrix Finset Cslib.Quantum
open scoped Kronecker ComplexOrder

/-! ### Wire Reversal of Dynamic 1D Circuits (`DynamicLineCircuit.rev`) and `blockRev4Circuit` -/

/-- Reverse a single `LineGate W` along the 1D wire order `q ↦ W - 1 - q`. -/
noncomputable def LineGate.rev {W : ℕ} : LineGate W → LineGate W
  | .single q U => .single q.rev U
  | .adj q hq U => .adj ⟨W - 1 - (q.val + 1), by omega⟩ (by dsimp only; omega)
      (swapGate * U * swapGate)

private theorem LineGate.support_rev {W : ℕ} (g : LineGate W) :
    g.rev.support = g.support.map Fin.revPerm.toEmbedding := by
  cases g with
  | single q U =>
    ext j; simp [LineGate.rev, LineGate.support_single]
  | adj q hq U =>
    ext j
    simp only [LineGate.rev, LineGate.support_adj, Finset.map_insert, Finset.map_singleton,
      Finset.mem_insert, Finset.mem_singleton, Equiv.coe_toEmbedding, Fin.revPerm_apply,
      Fin.ext_iff, Fin.val_rev]
    constructor <;> rintro (h | h)
    · right; omega
    · left; omega
    · right; omega
    · left; omega

private theorem LineGate.matrix_rev {W : ℕ} (g : LineGate W) :
    g.rev.toPlacedGate.matrix =
      permUnitary (wirePerm Fin.revPerm) * g.toPlacedGate.matrix *
        permUnitary (wirePerm Fin.revPerm) := by
  have hstar : permUnitary (wirePerm (Fin.revPerm (n := W))) =
      star (permUnitary (wirePerm Fin.revPerm)) := by
    rw [permUnitary_wirePerm_symm]; rfl
  have hgoal : permUnitary (wirePerm Fin.revPerm) * g.toPlacedGate.matrix *
        permUnitary (wirePerm Fin.revPerm) =
      star (permUnitary (wirePerm Fin.revPerm)) * g.toPlacedGate.matrix *
        permUnitary (wirePerm Fin.revPerm) := by
    rw [← hstar]
  rw [hgoal]
  cases g with
  | single q U =>
    change place (LineGate.singleEmb q.rev) U =
      star (permUnitary (wirePerm Fin.revPerm)) * place (LineGate.singleEmb q) U *
        permUnitary (wirePerm Fin.revPerm)
    rw [conj_permUnitary_place]
    congr 1
  | adj q hq U =>
    let q' : Fin W := ⟨W - 1 - (q.val + 1), by omega⟩
    have hq' : q'.val + 1 < W := by dsimp only [q']; omega
    change place (LineGate.adjEmb q' hq') (swapGate * U * swapGate) =
      star (permUnitary (wirePerm Fin.revPerm)) * place (LineGate.adjEmb q hq) U *
        permUnitary (wirePerm Fin.revPerm)
    rw [conj_permUnitary_place]
    apply Subtype.ext; ext y x
    rw [place_apply, place_apply]
    have h0 : LineGate.adjEmb q' hq' 0 = (LineGate.adjEmb q hq).trans Fin.revPerm.toEmbedding 1 :=
      Fin.ext (by simp [q', Fin.val_rev]; omega)
    have h1 : LineGate.adjEmb q' hq' 1 = (LineGate.adjEmb q hq).trans Fin.revPerm.toEmbedding 0 :=
      Fin.ext (by simp [q', Fin.val_rev]; omega)
    have hiff : (∀ j, (¬∃ i : Fin 2, LineGate.adjEmb q' hq' i = j) → y j = x j) ↔
        (∀ j, (¬∃ i : Fin 2, ((LineGate.adjEmb q hq).trans Fin.revPerm.toEmbedding) i = j) →
          y j = x j) := by
      constructor <;> intro h j hj
      · exact h j fun ⟨i, hi⟩ => by
          fin_cases i
          · exact hj ⟨1, h0.symm.trans hi⟩
          · exact hj ⟨0, h1.symm.trans hi⟩
      · exact h j fun ⟨i, hi⟩ => by
          fin_cases i
          · exact hj ⟨1, h1.trans hi⟩
          · exact hj ⟨0, h0.trans hi⟩
    rw [if_congr hiff rfl rfl]
    split_ifs
    · rw [Submonoid.coe_mul, Submonoid.coe_mul, Matrix.mul_apply]
      let f : (Fin 2 → Bool) → (Fin 2 → Bool) := fun v i => if i = 0 then v 1 else v 0
      rw [Finset.sum_eq_single (f (x ∘ LineGate.adjEmb q' hq'))]
      · rw [Matrix.mul_apply, Finset.sum_eq_single (f (y ∘ LineGate.adjEmb q' hq'))]
        · rw [swapGate_apply, swapGate_apply, ite_eq_left (by simp [f]),
            ite_eq_left (by simp [f]), one_mul, mul_one]
          have hy : f (y ∘ LineGate.adjEmb q' hq') =
              y ∘ (LineGate.adjEmb q hq).trans Fin.revPerm.toEmbedding := by
            funext i; fin_cases i <;> simp [f, h0, h1]
          have hx : f (x ∘ LineGate.adjEmb q' hq') =
              x ∘ (LineGate.adjEmb q hq).trans Fin.revPerm.toEmbedding := by
            funext i; fin_cases i <;> simp [f, h0, h1]
          rw [hy, hx]
        · intro z _ hz
          rw [swapGate_apply, ite_eq_right, zero_mul]
          rintro ⟨ha, hb⟩; apply hz; funext i; fin_cases i
          · exact hb.symm
          · exact ha.symm
        · simp
      · intro z _ hz
        rw [swapGate_apply, ite_eq_right, mul_zero]
        rintro ⟨ha, hb⟩; apply hz; funext i; fin_cases i
        · exact ha
        · exact hb
      · simp
    · rfl

/-- Reverse a `LineLayer W` along `q ↦ W - 1 - q`. -/
noncomputable def LineLayer.rev {W : ℕ} (L : LineLayer W) : LineLayer W where
  gates := L.gates.map LineGate.rev
  pairwise_disjoint := by
    rw [List.pairwise_map]
    refine L.pairwise_disjoint.imp fun {g₁ g₂} h => ?_
    rw [LineGate.support_rev, LineGate.support_rev, Finset.disjoint_map]; exact h

private theorem LineLayer.matrix_rev {W : ℕ} (L : LineLayer W) :
    L.rev.matrix =
      permUnitary (wirePerm Fin.revPerm) * L.matrix * permUnitary (wirePerm Fin.revPerm) := by
  rcases L with ⟨gs, hpd⟩
  have hmul_self : permUnitary (wirePerm (Fin.revPerm (n := W))) *
      permUnitary (wirePerm Fin.revPerm) = 1 := by
    rw [permUnitary_wirePerm_mul]
    have h : (Fin.revPerm (n := W)).trans Fin.revPerm = Equiv.refl _ := by ext i; simp
    rw [h, permUnitary_wirePerm_refl]
  induction gs with
  | nil =>
    change (⟨[], _⟩ : LineLayer W).matrix = _
    rw [LineLayer.matrix_mk_nil, mul_one, hmul_self]
  | cons g rest ih =>
    have hcons := List.pairwise_cons.mp hpd
    change (⟨g.rev :: rest.map LineGate.rev, _⟩ : LineLayer W).matrix = _
    rw [LineLayer.matrix_mk_cons, LineLayer.matrix_mk_cons]
    have hrest : (⟨rest.map LineGate.rev, _⟩ : LineLayer W).matrix =
        (⟨rest, hcons.2⟩ : LineLayer W).rev.matrix := rfl
    rw [hrest, ih hcons.2, LineGate.matrix_rev]
    calc permUnitary (wirePerm Fin.revPerm) * (⟨rest, hcons.2⟩ : LineLayer W).matrix *
            permUnitary (wirePerm Fin.revPerm) *
          (permUnitary (wirePerm Fin.revPerm) * g.toPlacedGate.matrix *
            permUnitary (wirePerm Fin.revPerm))
        = permUnitary (wirePerm Fin.revPerm) * (⟨rest, hcons.2⟩ : LineLayer W).matrix *
            (permUnitary (wirePerm Fin.revPerm) * permUnitary (wirePerm Fin.revPerm)) *
          g.toPlacedGate.matrix * permUnitary (wirePerm Fin.revPerm) := by simp only [mul_assoc]
      _ = _ := by rw [hmul_self, mul_one]; simp only [mul_assoc]

/-- Reverse a `DynamicLineCircuit W` along the 1D wire order `q ↦ W - 1 - q`, preserving exact
depth and conjugating the implemented channel by `permUnitary (wirePerm Fin.revPerm)`. -/
noncomputable def DynamicLineCircuit.rev {W : ℕ} : DynamicLineCircuit W → DynamicLineCircuit W
  | .nil => .nil
  | .unitary L rest => .unitary L.rev rest.rev
  | .measure M branch =>
      .measure (M.map Fin.revPerm.toEmbedding) fun m =>
        (branch fun q => m ⟨Fin.revPerm q.1, Finset.mem_map.mpr ⟨q.1, q.2, rfl⟩⟩).rev

theorem DynamicLineCircuit.depth_rev {W : ℕ} (C : DynamicLineCircuit W) :
    C.rev.depth = C.depth := by
  induction C with
  | nil => rfl
  | unitary L rest ih =>
    rw [rev, depth_unitary, depth_unitary, ih]
  | measure M branch ih =>
    rw [rev, depth_measure, depth_measure]
    congr 1
    let e : (M.map Fin.revPerm.toEmbedding → Bool) ≃ (M → Bool) :=
      { toFun := fun m q => m ⟨Fin.revPerm q.1, Finset.mem_map.mpr ⟨q.1, q.2, rfl⟩⟩
        invFun := fun m q => m ⟨Fin.revPerm q.1, by
          obtain ⟨a, ha, haq⟩ := Finset.mem_map.mp q.2
          have : Fin.revPerm q.1 = a := by rw [← haq]; simp
          rw [this]; exact ha⟩
        left_inv := fun m => by funext q; dsimp only; congr 1; apply Subtype.ext; simp
        right_inv := fun m => by funext q; dsimp only; congr 1; apply Subtype.ext; simp }
    apply le_antisymm
    · refine Finset.sup_le fun m _ => ?_
      change (branch (e m)).rev.depth ≤ _
      rw [ih (e m)]
      exact Finset.le_sup (f := fun m' => (branch m').depth) (Finset.mem_univ (e m))
    · refine Finset.sup_le fun m' _ => ?_
      have h1 : (branch (e (e.symm m'))).rev.depth ≤
          Finset.univ.sup fun m => (branch (e m)).rev.depth :=
        Finset.le_sup (f := fun m => (branch (e m)).rev.depth) (Finset.mem_univ (e.symm m'))
      rw [Equiv.apply_symm_apply, ih m'] at h1
      exact h1

theorem DynamicLineCircuit.applyChannelExt_rev {W : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    (C : DynamicLineCircuit W) (ρ : Matrix ((Fin W → Bool) × E) ((Fin W → Bool) × E) ℂ) :
    let P := permUnitary (wirePerm (Fin.revPerm (n := W)))
    C.rev.applyChannelExt (unitaryChannel (onFirst (κ := E) P) ρ) =
      unitaryChannel (onFirst (κ := E) P) (C.applyChannelExt ρ) := by
  intro P
  have hP2 : P * P = 1 := by
    rw [permUnitary_wirePerm_mul]
    have h : (Fin.revPerm (n := W)).trans Fin.revPerm = Equiv.refl _ := by ext i; simp
    rw [h, permUnitary_wirePerm_refl]
  have hPstar : P.valᴴ = P.val := by
    have hs : star P = P := by rw [permUnitary_wirePerm_symm]; rfl
    exact congrArg Subtype.val hs
  have hPK : (P.val ⊗ₖ (1 : Matrix E E ℂ)) * (P.val ⊗ₖ (1 : Matrix E E ℂ)) = 1 := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
    have h1 : P.val * P.val = 1 := congrArg Subtype.val hP2
    rw [h1, Matrix.one_kronecker_one]
  have hPKH : (P.val ⊗ₖ (1 : Matrix E E ℂ))ᴴ = P.val ⊗ₖ (1 : Matrix E E ℂ) := by
    rw [Matrix.conjTranspose_kronecker, hPstar, Matrix.conjTranspose_one]
  induction C generalizing ρ with
  | nil => rw [rev, applyChannelExt_nil, applyChannelExt_nil]
  | unitary L rest ih =>
    rw [rev, applyChannelExt_unitary, applyChannelExt_unitary]
    have hconj :
        (L.rev.matrix.val ⊗ₖ (1 : Matrix E E ℂ)) *
            unitaryChannel (onFirst (κ := E) P) ρ *
            (L.rev.matrix.val ⊗ₖ (1 : Matrix E E ℂ))ᴴ =
          unitaryChannel (onFirst (κ := E) P)
            ((L.matrix.val ⊗ₖ (1 : Matrix E E ℂ)) * ρ *
              (L.matrix.val ⊗ₖ (1 : Matrix E E ℂ))ᴴ) := by
      simp only [unitaryChannel_eq_mul, Cslib.Quantum.coe_onFirst, LineLayer.matrix_rev,
        Submonoid.coe_mul]
      have hLrev : (P.val * L.matrix.val * P.val) ⊗ₖ (1 : Matrix E E ℂ) =
          (P.val ⊗ₖ (1 : Matrix E E ℂ)) * (L.matrix.val ⊗ₖ (1 : Matrix E E ℂ)) *
            (P.val ⊗ₖ (1 : Matrix E E ℂ)) := by
        rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one]
      rw [hLrev, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hPKH]
      set PK := P.val ⊗ₖ (1 : Matrix E E ℂ)
      set LK := L.matrix.val ⊗ₖ (1 : Matrix E E ℂ)
      simp only [Matrix.mul_assoc]
      have h1 : PK * (LK * (PK * (PK * (ρ * (PK * (PK * (LKᴴ * PK))))))) =
          PK * (LK * (ρ * (LKᴴ * PK))) := by
        rw [← Matrix.mul_assoc PK PK, hPK, Matrix.one_mul, ← Matrix.mul_assoc PK PK, hPK,
          Matrix.one_mul]
      exact h1
    rw [hconj, ih]
  | measure M branch ih =>
    rw [rev, applyChannelExt_measure, applyChannelExt_measure]
    let e : (M.map Fin.revPerm.toEmbedding → Bool) ≃ (M → Bool) :=
      { toFun := fun m q => m ⟨Fin.revPerm q.1, Finset.mem_map.mpr ⟨q.1, q.2, rfl⟩⟩
        invFun := fun m q => m ⟨Fin.revPerm q.1, by
          obtain ⟨a, ha, haq⟩ := Finset.mem_map.mp q.2
          have : Fin.revPerm q.1 = a := by rw [← haq]; simp
          rw [this]; exact ha⟩
        left_inv := fun m => by funext q; dsimp only; congr 1; apply Subtype.ext; simp
        right_inv := fun m => by funext q; dsimp only; congr 1; apply Subtype.ext; simp }
    have hproj : ∀ m : M.map Fin.revPerm.toEmbedding → Bool,
        projMatrix (M.map Fin.revPerm.toEmbedding) m =
          P.val * projMatrix M (e m) * P.val := by
      intro m; ext y x
      rw [projMatrix_apply, Matrix.mul_apply]
      rw [Finset.sum_eq_single (wirePerm Fin.revPerm x)]
      · rw [Matrix.mul_apply, Finset.sum_eq_single (wirePerm Fin.revPerm y)]
        · conv_rhs =>
            rw [permUnitary_apply, permUnitary_apply,
              ite_eq_left (by funext q; simp [wirePerm_apply]), ite_eq_left rfl, one_mul, mul_one,
              projMatrix_apply]
          have hiff : (y = x ∧ ∀ q : M.map Fin.revPerm.toEmbedding, x q.1 = m q) ↔
              (wirePerm Fin.revPerm y = wirePerm Fin.revPerm x ∧
                ∀ q : M, wirePerm Fin.revPerm x q.1 = e m q) := by
            constructor
            · rintro ⟨hyx, hxm⟩
              exact ⟨by rw [hyx], fun q => by
                simpa [wirePerm_apply, e] using
                  hxm ⟨Fin.revPerm q.1, Finset.mem_map.mpr ⟨q.1, q.2, rfl⟩⟩⟩
            · rintro ⟨hyx, hxm⟩
              refine ⟨(wirePerm Fin.revPerm).injective hyx, fun q => ?_⟩
              obtain ⟨a, ha, haq⟩ := Finset.mem_map.mp q.2
              have hq1 : q = ⟨Fin.revPerm a, Finset.mem_map.mpr ⟨a, ha, rfl⟩⟩ :=
                Subtype.ext haq.symm
              rw [hq1]; simpa [wirePerm_apply, e] using hxm ⟨a, ha⟩
          exact if_congr hiff rfl rfl
        · intro z _ hz
          rw [permUnitary_apply, ite_eq_right (fun h => hz (by
            funext q; rw [h, wirePerm_apply, wirePerm_apply]; simp)), zero_mul]
        · simp
      · intro z _ hz; rw [permUnitary_apply, ite_eq_right hz, mul_zero]
      · simp
    have hsum_lin :
        unitaryChannel (onFirst (κ := E) P)
          (∑ m' : M → Bool,
            (branch m').applyChannelExt
              ((projMatrix M m' ⊗ₖ (1 : Matrix E E ℂ)) * ρ *
                (projMatrix M m' ⊗ₖ (1 : Matrix E E ℂ))ᴴ)) =
        ∑ m' : M → Bool,
          unitaryChannel (onFirst (κ := E) P)
            ((branch m').applyChannelExt
              ((projMatrix M m' ⊗ₖ (1 : Matrix E E ℂ)) * ρ *
                (projMatrix M m' ⊗ₖ (1 : Matrix E E ℂ))ᴴ)) := by
      simp only [unitaryChannel_eq_mul, Finset.mul_sum, Finset.sum_mul]
    rw [hsum_lin]
    refine Fintype.sum_equiv e _ _ fun m => ?_
    have hconj :
        (projMatrix (M.map Fin.revPerm.toEmbedding) m ⊗ₖ (1 : Matrix E E ℂ)) *
            unitaryChannel (onFirst (κ := E) P) ρ *
            (projMatrix (M.map Fin.revPerm.toEmbedding) m ⊗ₖ (1 : Matrix E E ℂ))ᴴ =
          unitaryChannel (onFirst (κ := E) P)
            ((projMatrix M (e m) ⊗ₖ (1 : Matrix E E ℂ)) * ρ *
              (projMatrix M (e m) ⊗ₖ (1 : Matrix E E ℂ))ᴴ) := by
      rw [hproj m]
      have hK : (P.val * projMatrix M (e m) * P.val) ⊗ₖ (1 : Matrix E E ℂ) =
          (P.val ⊗ₖ (1 : Matrix E E ℂ)) * (projMatrix M (e m) ⊗ₖ (1 : Matrix E E ℂ)) *
            (P.val ⊗ₖ (1 : Matrix E E ℂ)) := by
        rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one]
      rw [hK, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hPKH]
      simp only [unitaryChannel_eq_mul, Cslib.Quantum.coe_onFirst, hPKH]
      set PK := P.val ⊗ₖ (1 : Matrix E E ℂ)
      set PM := projMatrix M (e m) ⊗ₖ (1 : Matrix E E ℂ)
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc PK PK, hPK, Matrix.one_mul, ← Matrix.mul_assoc PK PK, hPK,
        Matrix.one_mul]
    rw [hconj]
    change (branch (e m)).rev.applyChannelExt _ = _
    rw [ih (e m)]

theorem DynamicLineCircuit.implementsUnitary_rev {W : ℕ} {C : DynamicLineCircuit W}
    {anc : Finset (Fin W)} {U : unitaryGroup (Fin W → Bool) ℂ}
    (h : C.ImplementsUnitary anc U) :
    let P := permUnitary (wirePerm (Fin.revPerm (n := W)))
    C.rev.ImplementsUnitary (anc.map Fin.revPerm.toEmbedding) (P * U * P) := by
  intro P
  rw [DynamicLineCircuit.implementsUnitary_iff]
  intro E _ _ ρ hρ
  have hP2 : P * P = 1 := by
    rw [permUnitary_wirePerm_mul]
    have h' : (Fin.revPerm (n := W)).trans Fin.revPerm = Equiv.refl _ := by ext i; simp
    rw [h', permUnitary_wirePerm_refl]
  have hPstar : P.valᴴ = P.val := by
    have hs : star P = P := by rw [permUnitary_wirePerm_symm]; rfl
    exact congrArg Subtype.val hs
  have hPK : (P.val ⊗ₖ (1 : Matrix E E ℂ)) * (P.val ⊗ₖ (1 : Matrix E E ℂ)) = 1 := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
    have h1 : P.val * P.val = 1 := congrArg Subtype.val hP2
    rw [h1, Matrix.one_kronecker_one]
  have hPKH : (P.val ⊗ₖ (1 : Matrix E E ℂ))ᴴ = P.val ⊗ₖ (1 : Matrix E E ℂ) := by
    rw [Matrix.conjTranspose_kronecker, hPstar, Matrix.conjTranspose_one]
  have hinv : unitaryChannel (onFirst (κ := E) P) (unitaryChannel (onFirst (κ := E) P) ρ) = ρ := by
    simp only [unitaryChannel_eq_mul, Cslib.Quantum.coe_onFirst, hPKH]
    set PK := P.val ⊗ₖ (1 : Matrix E E ℂ)
    calc PK * (PK * ρ * PK) * PK = (PK * PK) * ρ * (PK * PK) := by simp only [Matrix.mul_assoc]
      _ = ρ := by rw [hPK, Matrix.one_mul, Matrix.mul_one]
  have hsupp : SupportedOnAncZero anc (unitaryChannel (onFirst (κ := E) P) ρ) := by
    rw [supportedOnAncZero_iff]
    rw [supportedOnAncZero_iff] at hρ
    intro p q hpq
    simp only [unitaryChannel_eq_mul, Cslib.Quantum.coe_onFirst, hPKH, Matrix.mul_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (wirePerm Fin.revPerm q.1, q.2)]
    · rw [Finset.sum_eq_single (wirePerm Fin.revPerm p.1, p.2)]
      · rw [hρ (wirePerm Fin.revPerm p.1, p.2) (wirePerm Fin.revPerm q.1, q.2)]
        · ring
        · rcases hpq with ⟨a, ha, hpa⟩ | ⟨a, ha, hqa⟩
          · exact Or.inl ⟨Fin.revPerm a, Finset.mem_map.mpr ⟨a, ha, rfl⟩, by
              simpa [wirePerm_apply] using hpa⟩
          · exact Or.inr ⟨Fin.revPerm a, Finset.mem_map.mpr ⟨a, ha, rfl⟩, by
              simpa [wirePerm_apply] using hqa⟩
      · intro s _ hs
        by_cases h1 : p.1 = wirePerm Fin.revPerm s.1 ∧ p.2 = s.2
        · exfalso; apply hs
          exact Prod.ext (by funext i; dsimp only; rw [h1.1, wirePerm_apply, wirePerm_apply]; simp)
            h1.2.symm
        · by_cases h1a : p.1 = wirePerm Fin.revPerm s.1
          · have h2 : p.2 ≠ s.2 := fun h2 => h1 ⟨h1a, h2⟩
            rw [ite_eq_right h2, mul_zero, zero_mul]
          · rw [permUnitary_apply, ite_eq_right h1a, zero_mul, zero_mul]
      · simp
    · intro r _ hr
      by_cases h1 : r.1 = wirePerm Fin.revPerm q.1 ∧ r.2 = q.2
      · exfalso; exact hr (Prod.ext h1.1 h1.2)
      · by_cases h1a : r.1 = wirePerm Fin.revPerm q.1
        · have h2 : r.2 ≠ q.2 := fun h2 => h1 ⟨h1a, h2⟩
          rw [ite_eq_right h2, mul_zero, mul_zero]
        · rw [permUnitary_apply, ite_eq_right h1a, zero_mul, mul_zero]
    · simp
  conv_lhs => rw [← hinv]
  rw [DynamicLineCircuit.implementsUnitary_iff] at h
  rw [applyChannelExt_rev, h E _ hsupp]
  simp only [unitaryChannel_eq_mul, Cslib.Quantum.coe_onFirst, Submonoid.coe_mul, hPKH]
  have hK : (P.val * U.val * P.val) ⊗ₖ (1 : Matrix E E ℂ) =
      (P.val ⊗ₖ (1 : Matrix E E ℂ)) * (U.val ⊗ₖ (1 : Matrix E E ℂ)) *
        (P.val ⊗ₖ (1 : Matrix E E ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one]
  rw [hK, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hPKH]
  simp only [Matrix.mul_assoc]; rfl

/-- Wire permutation reversing each 4-qubit block `(4k, 4k+1, 4k+2, 4k+3)` in place. -/
@[expose] def blockRev4WirePerm (n : ℕ) : Equiv.Perm (Fin (4 * n)) :=
  invPerm
    (fun q => ⟨4 * (q.val / 4) + (3 - q.val % 4), by omega⟩)
    (fun q => Fin.ext (by dsimp only; omega))

/-- Depth-`≤ 8` circuit reversing each 4-qubit block `(4k, 4k+1, 4k+2, 4k+3)` in place. -/
noncomputable def blockRev4Circuit (n : ℕ) : LineCircuit (4 * n) :=
  let rev4 : LineCircuit 4 :=
    swapPairCircuit (W := 4) 0 3 (by decide) ++ swapPairCircuit (W := 4) 1 2 (by decide)
  LineCircuit.mergeList
    ((List.finRange n).map fun k => rev4.shift (4 * k.val) (by omega))
    (by
      rw [List.pairwise_map]
      refine List.Pairwise.imp (fun {k₁ k₂} hlt => ?_) (List.pairwise_lt_finRange n)
      rw [Finset.disjoint_left]
      intro q hq1 hq2
      rw [LineCircuit.mem_support_iff] at hq1 hq2
      obtain ⟨L₁, hL1, hq1⟩ := hq1
      obtain ⟨L₂, hL2, hq2⟩ := hq2
      obtain ⟨j₁, hj1, rfl⟩ := List.mem_iff_getElem.mp hL1
      obtain ⟨j₂, hj2, rfl⟩ := List.mem_iff_getElem.mp hL2
      rw [LineCircuit.getElem_shift, LineLayer.support_shift, Finset.mem_map] at hq1 hq2
      obtain ⟨a₁, _, ha1⟩ := hq1
      obtain ⟨a₂, _, ha2⟩ := hq2
      have h1 := congrArg Fin.val ha1
      have h2 := congrArg Fin.val ha2
      simp only [Cslib.Quantum.blockEmb_apply_val] at h1 h2
      have := a₁.isLt; have := a₂.isLt; have : k₁.val < k₂.val := hlt; omega)

theorem depth_blockRev4Circuit_le (n : ℕ) : (blockRev4Circuit n).depth ≤ 8 := by
  refine LineCircuit.depth_mergeList_le _ _ 8 fun C hC => ?_
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hC
  rw [LineCircuit.depth_shift, LineCircuit.depth_append]
  have h1 := depth_swapPairCircuit_le (W := 4) 0 3 (by decide)
  have h2 := depth_swapPairCircuit_le (W := 4) 1 2 (by decide)
  omega

theorem matrix_blockRev4Circuit (n : ℕ) :
    (blockRev4Circuit n).matrix = permUnitary (wirePerm (blockRev4WirePerm n)) := by
  let rev4 : LineCircuit 4 :=
    swapPairCircuit (W := 4) 0 3 (by decide) ++ swapPairCircuit (W := 4) 1 2 (by decide)
  have hrev4 : rev4.matrix = permUnitary (wirePerm (Fin.revPerm (n := 4))) := by
    have hswap : ∀ i j : Fin 4, swapUnitary i j = permUnitary (wirePerm (Equiv.swap i j)) :=
      fun i j => by apply Subtype.ext; ext y x; rw [swapUnitary_apply, permUnitary_apply]; rfl
    rw [LineCircuit.matrix_append, matrix_swapPairCircuit 0 3 (by decide) (by decide),
      matrix_swapPairCircuit 1 2 (by decide) (by decide), hswap, hswap,
      permUnitary_wirePerm_mul]
    congr 2; ext i; fin_cases i <;> decide
  have hshift : ∀ k : Fin n,
      (rev4.shift (4 * k.val) (by omega : 4 * k.val + 4 ≤ 4 * n)).matrix =
        permUnitary (wirePerm (invPerm
          (fun q : Fin (4 * n) =>
            if q.val / 4 = k.val then ⟨4 * k.val + (3 - q.val % 4), by omega⟩ else q)
          (fun q => Fin.ext (by
            by_cases h : q.val / 4 = k.val
            · simp only [h, ↓reduceIte]
              have hd : (4 * k.val + (3 - q.val % 4)) / 4 = k.val := by omega
              simp only [hd, ↓reduceIte]; omega
            · simp [h])))) := by
    intro k
    apply Subtype.ext; ext y x
    rw [LineCircuit.matrix_shift_apply, hrev4, permUnitary_apply, permUnitary_apply]
    let e : Fin 4 ↪ Fin (4 * n) :=
      Cslib.Quantum.blockEmb (4 * k.val) (by omega : 4 * k.val + 4 ≤ 4 * n)
    let σk : Equiv.Perm (Fin (4 * n)) := invPerm
      (fun q : Fin (4 * n) =>
        if q.val / 4 = k.val then ⟨4 * k.val + (3 - q.val % 4), by omega⟩ else q)
      (fun q => Fin.ext (by
        by_cases h : q.val / 4 = k.val
        · simp only [h, ↓reduceIte]
          have hd : (4 * k.val + (3 - q.val % 4)) / 4 = k.val := by omega
          simp only [hd, ↓reduceIte]; omega
        · simp [h]))
    have hiff :
        (Cslib.Quantum.AgreeOff e y x ∧ y ∘ e = wirePerm Fin.revPerm (x ∘ e)) ↔
        y = wirePerm σk x := by
      constructor
      · rintro ⟨hoff, hin⟩
        funext q
        rw [wirePerm_apply]
        by_cases hq : q.val / 4 = k.val
        · have hemb : e ⟨q.val % 4, Nat.mod_lt _ (by decide)⟩ = q :=
            Fin.ext (by simp [e]; omega)
          have := congrFun hin ⟨q.val % 4, Nat.mod_lt _ (by decide)⟩
          simp only [Function.comp_apply, hemb, wirePerm_apply, Fin.revPerm_apply] at this
          rw [this]
          congr 1; apply Fin.ext
          simp only [σk, invPerm_apply, hq, ↓reduceIte, e,
            Cslib.Quantum.blockEmb_apply_val, Fin.val_rev]
          omega
        · simp only [σk, invPerm_apply, hq, ↓reduceIte]
          exact hoff q fun i hi => by
            have hv := congrArg Fin.val hi
            simp only [e, Cslib.Quantum.blockEmb_apply_val] at hv
            have := i.isLt; omega
      · intro hy; subst hy
        refine ⟨fun q hnq => ?_, funext fun i => ?_⟩
        · have hne : q.val / 4 ≠ k.val := fun he =>
            hnq ⟨q.val % 4, Nat.mod_lt _ (by decide)⟩ (Fin.ext (by simp [e]; omega))
          simp [wirePerm_apply, σk, invPerm_apply, hne]
        · simp only [Function.comp_apply, wirePerm_apply, σk, invPerm_apply, Fin.revPerm_apply]
          have hd : (e i).val / 4 = k.val := by
            simp only [e, Cslib.Quantum.blockEmb_apply_val]; have := i.isLt; omega
          rw [ite_eq_left hd]
          congr 1; apply Fin.ext
          simp only [e, Cslib.Quantum.blockEmb_apply_val, Fin.val_rev]
          have := i.isLt; omega
    change (if Cslib.Quantum.AgreeOff e y x then
        if y ∘ e = wirePerm Fin.revPerm (x ∘ e) then 1 else 0 else 0) = _
    by_cases hc : y = wirePerm σk x
    · obtain ⟨h1, h2⟩ := hiff.mpr hc
      rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left hc]
    · rw [ite_eq_right hc]
      by_cases h1 : Cslib.Quantum.AgreeOff e y x
      · rw [ite_eq_left h1, ite_eq_right fun h2 => hc (hiff.mp ⟨h1, h2⟩)]
      · rw [ite_eq_right h1]
  have hfold_mul : ∀ (Cs : List (LineCircuit (4 * n))) (A : unitaryGroup (Fin (4 * n) → Bool) ℂ),
      Cs.foldr (fun C acc => acc * C.matrix) A = A * Cs.foldr (fun C acc => acc * C.matrix) 1 := by
    intro Cs A
    induction Cs with
    | nil => simp
    | cons C rest ihC => simp only [List.foldr_cons, ihC, mul_assoc]
  have hgen : ∀ (m : ℕ) (hm : m ≤ n),
      ((List.finRange m).map fun k =>
          rev4.shift (4 * k.val) (by omega : 4 * k.val + 4 ≤ 4 * n)).foldr
          (fun C acc => acc * C.matrix) 1 =
        permUnitary (wirePerm (invPerm
          (fun q : Fin (4 * n) =>
            if q.val / 4 < m then ⟨4 * (q.val / 4) + (3 - q.val % 4), by omega⟩ else q)
          (fun q => Fin.ext (by
            by_cases h : q.val / 4 < m
            · simp only [h, ↓reduceIte]
              have hd : (4 * (q.val / 4) + (3 - q.val % 4)) / 4 = q.val / 4 := by omega
              simp only [hd, h, ↓reduceIte]; omega
            · simp [h])))) := by
    intro m hm
    induction m with
    | zero =>
      simp only [List.finRange_zero, List.map_nil, List.foldr_nil]
      rw [← permUnitary_wirePerm_refl]
      congr 1
    | succ m ih =>
      have hsplit : List.finRange (m + 1) =
          (List.finRange m).map (Fin.castLE (Nat.le_succ m)) ++ [⟨m, Nat.lt_succ_self m⟩] := by
        rw [List.finRange_succ_last]; rfl
      rw [hsplit, List.map_append, List.map_singleton, List.foldr_append, List.foldr_cons,
        List.foldr_nil, one_mul]
      have hmap : ((List.finRange m).map (Fin.castLE (Nat.le_succ m))).map
            (fun k => rev4.shift (4 * k.val) (by omega : 4 * k.val + 4 ≤ 4 * n)) =
          (List.finRange m).map
            (fun k => rev4.shift (4 * k.val) (by omega : 4 * k.val + 4 ≤ 4 * n)) := by
        rw [List.map_map]; rfl
      rw [hmap, hfold_mul, ih (by omega), hshift ⟨m, by omega⟩, permUnitary_wirePerm_mul]
      congr 2; ext q
      simp only [Equiv.trans_apply, invPerm_apply]
      by_cases hlt : q.val / 4 < m
      · have hlt' : q.val / 4 < m + 1 := by omega
        have hne : q.val / 4 ≠ m := by omega
        simp [hlt, hlt', hne]
      · by_cases he : q.val / 4 = m
        · have hd : (4 * m + (3 - q.val % 4)) / 4 = m := by omega
          simp [he, hd]
        · have hlt' : ¬(q.val / 4 < m + 1) := by omega
          simp [hlt, he, hlt']
  rw [blockRev4Circuit, LineCircuit.matrix_mergeList]
  change ((List.finRange n).map fun k =>
      rev4.shift (4 * k.val) (by omega : 4 * k.val + 4 ≤ 4 * n)).foldr
      (fun C acc => acc * C.matrix) 1 = _
  rw [hgen n le_rfl]
  congr 2; ext q
  have hlt : q.val / 4 < n := by omega
  simp [blockRev4WirePerm, invPerm_apply, hlt]

/-! ### `4n`-Qubit Logarithmic-Depth Classical-Constant Adders (LSB-First and MSB-First) -/

/-- Exact permutation applying `if mask k then CNOT(4k → 4k+1)` for `k < m` (`m ≤ n`). -/
@[expose] def classicalCnotInitPerm (n m : ℕ) (mask : ℕ → Bool) :
    Equiv.Perm (Fin (4 * n) → Bool) :=
  invPerm
    (fun x q =>
      if h : q.val / 4 < m ∧ q.val % 4 = 1 then
        x q ^^ (x ⟨4 * (q.val / 4), by omega⟩ && mask (q.val / 4))
      else x q)
    (fun x => by
      funext q
      by_cases h : q.val / 4 < m ∧ q.val % 4 = 1
      · have h0 : ¬((4 * (q.val / 4)) / 4 < m ∧ (4 * (q.val / 4)) % 4 = 1) := by omega
        rw [dite_eq_left h]; dsimp only
        rw [dite_eq_left h, dite_eq_right h0, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
      · rw [dite_eq_right h]; dsimp only; rw [dite_eq_right h])

/-- Depth-`≤ 1` circuit applying `if mask k then CNOT(4k → 4k+1) else I` for `k < m` (`m ≤ n`). -/
noncomputable def classicalCnotInitCircuit (n m : ℕ) (hm : m ≤ n) (mask : ℕ → Bool) :
    LineCircuit (4 * n) :=
  LineCircuit.mergeList
    ((List.finRange m).map fun k =>
      [LineLayer.singleton (.adj ⟨4 * k.val, by omega⟩ (by dsimp only; omega)
        (if mask k.val then Gate.cnot else 1))])
    (by
      rw [List.pairwise_map]
      refine List.Pairwise.imp (fun {k₁ k₂} hlt => ?_) (List.pairwise_lt_finRange m)
      rw [Finset.disjoint_left]
      intro q h1 h2
      simp only [LineCircuit.support_cons, LineCircuit.support_nil, Finset.union_empty,
        LineLayer.support_singleton, LineGate.support_adj, Finset.mem_insert,
        Finset.mem_singleton] at h1 h2
      have : k₁.val < k₂.val := hlt
      rcases h1 with rfl | rfl <;> rcases h2 with h | h <;>
        (have := congrArg Fin.val h; dsimp only at this; omega))

private theorem depth_classicalCnotInitCircuit_le (n m : ℕ) (hm : m ≤ n) (mask : ℕ → Bool) :
    (classicalCnotInitCircuit n m hm mask).depth ≤ 1 := by
  refine LineCircuit.depth_mergeList_le _ _ 1 fun C hC => ?_
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hC
  simp [LineCircuit.depth_cons, LineCircuit.depth_nil]

private theorem matrix_adj_condCnot {W : ℕ} (q : Fin W) (hq : q.val + 1 < W) (b : Bool) :
    (LineGate.adj q hq (if b then Gate.cnot else 1)).toPlacedGate.matrix =
      permUnitary (invPerm
        (fun x => Function.update x ⟨q.val + 1, hq⟩ (x ⟨q.val + 1, hq⟩ ^^ (x q && b)))
        (fun x => by
          funext j
          by_cases hj : j = ⟨q.val + 1, hq⟩
          · subst hj
            have hne : q ≠ ⟨q.val + 1, hq⟩ := fun h => by
              have := congrArg Fin.val h; dsimp only at this; omega
            simp [Function.update, hne]
          · simp [Function.update, hj])) := by
  cases b
  · apply Subtype.ext; ext y x
    change (place (LineGate.adjEmb q hq) (1 : Gate 2) : Matrix _ _ ℂ) y x = _
    rw [place_apply, permUnitary_apply, invPerm_apply]
    simp only [Submonoid.coe_one, Matrix.one_apply, Bool.and_false, Bool.xor_false,
      Function.update_eq_self]
    have hiff :
        ((∀ j, (¬∃ i, LineGate.adjEmb q hq i = j) → y j = x j) ∧
          y ∘ LineGate.adjEmb q hq = x ∘ LineGate.adjEmb q hq) ↔ y = x := by
      constructor
      · rintro ⟨hoff, hin⟩; funext j
        by_cases hj0 : j = q
        · subst hj0; simpa using congrFun hin 0
        · by_cases hj1 : j = ⟨q.val + 1, hq⟩
          · subst hj1; simpa using congrFun hin 1
          · exact hoff j fun ⟨i, hi⟩ => by
              fin_cases i
              · exact hj0 (by simpa using hi.symm)
              · exact hj1 (by simpa using hi.symm)
      · intro hy; subst hy; exact ⟨fun _ _ => rfl, rfl⟩
    by_cases hc : y = x
    · obtain ⟨h1, h2⟩ := hiff.mpr hc; rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left hc]
    · rw [ite_eq_right hc]
      by_cases h1 : ∀ j, (¬∃ i, LineGate.adjEmb q hq i = j) → y j = x j
      · rw [ite_eq_left h1, ite_eq_right fun h2 => hc (hiff.mp ⟨h1, h2⟩)]
      · rw [ite_eq_right h1]
  · simp only [↓reduceIte]
    apply Subtype.ext; ext y x
    change (place (LineGate.adjEmb q hq) Gate.cnot : Matrix _ _ ℂ) y x = _
    rw [place_apply, permUnitary_apply, invPerm_apply, Gate.cnot_apply]
    simp only [Bool.and_true]
    have hiff :
        ((∀ j, (¬∃ i, LineGate.adjEmb q hq i = j) → y j = x j) ∧
          y ∘ LineGate.adjEmb q hq =
            Function.update (x ∘ LineGate.adjEmb q hq) 1
              ((x ∘ LineGate.adjEmb q hq) 1 ^^ (x ∘ LineGate.adjEmb q hq) 0)) ↔
        y = Function.update x ⟨q.val + 1, hq⟩ (x ⟨q.val + 1, hq⟩ ^^ x q) := by
      have hne : q ≠ ⟨q.val + 1, hq⟩ := fun h => by
        have := congrArg Fin.val h; dsimp only at this; omega
      constructor
      · rintro ⟨hoff, hin⟩; funext j
        by_cases hj1 : j = ⟨q.val + 1, hq⟩
        · subst hj1; simpa [Function.update] using congrFun hin 1
        · rw [Function.update_of_ne hj1]
          by_cases hj0 : j = q
          · subst hj0; simpa [Function.update] using congrFun hin 0
          · exact hoff j fun ⟨i, hi⟩ => by
              fin_cases i
              · exact hj0 (by simpa using hi.symm)
              · exact hj1 (by simpa using hi.symm)
      · intro hy; subst hy
        refine ⟨fun j hj => ?_, funext fun i => ?_⟩
        · have hj1 : j ≠ ⟨q.val + 1, hq⟩ := fun h => hj ⟨1, h.symm⟩
          rw [Function.update_of_ne hj1]
        · fin_cases i <;> simp [Function.update, hne]
    by_cases hc : y = Function.update x ⟨q.val + 1, hq⟩ (x ⟨q.val + 1, hq⟩ ^^ x q)
    · obtain ⟨h1, h2⟩ := hiff.mpr hc; rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left hc]
    · rw [ite_eq_right hc]
      by_cases h1 : ∀ j, (¬∃ i, LineGate.adjEmb q hq i = j) → y j = x j
      · rw [ite_eq_left h1, ite_eq_right fun h2 => hc (hiff.mp ⟨h1, h2⟩)]
      · rw [ite_eq_right h1]

private theorem matrix_classicalCnotInitCircuit (n m : ℕ) (hm : m ≤ n) (mask : ℕ → Bool) :
    (classicalCnotInitCircuit n m hm mask).matrix =
      permUnitary (classicalCnotInitPerm n m mask) := by
  rw [classicalCnotInitCircuit, LineCircuit.matrix_mergeList]
  have hfold_mul : ∀ (Cs : List (LineCircuit (4 * n))) (A : unitaryGroup (Fin (4 * n) → Bool) ℂ),
      Cs.foldr (fun C acc => acc * C.matrix) A = A * Cs.foldr (fun C acc => acc * C.matrix) 1 := by
    intro Cs A
    induction Cs with
    | nil => simp
    | cons C rest ihC => simp only [List.foldr_cons, ihC, mul_assoc]
  induction m with
  | zero =>
    simp only [List.finRange_zero, List.map_nil, List.foldr_nil]
    rw [← permUnitary_refl]; congr 1
  | succ m ih =>
    have hsplit : List.finRange (m + 1) =
        (List.finRange m).map (Fin.castLE (Nat.le_succ m)) ++ [⟨m, Nat.lt_succ_self m⟩] := by
      rw [List.finRange_succ_last]; rfl
    rw [hsplit, List.map_append, List.map_singleton, List.foldr_append, List.foldr_cons,
      List.foldr_nil, one_mul]
    have hmap : ((List.finRange m).map (Fin.castLE (Nat.le_succ m))).map (fun k =>
          [LineLayer.singleton (W := 4 * n)
            (.adj ⟨4 * k.val, by have := k.isLt; omega⟩
              (by dsimp only; have := k.isLt; omega)
              (if mask k.val then Gate.cnot else 1))]) =
        (List.finRange m).map (fun k =>
          [LineLayer.singleton (W := 4 * n)
            (.adj ⟨4 * k.val, by have := k.isLt; omega⟩
              (by dsimp only; have := k.isLt; omega)
              (if mask k.val then Gate.cnot else 1))]) := by
      rw [List.map_map]; rfl
    rw [hmap, hfold_mul, ih (by omega), LineCircuit.matrix_cons, LineCircuit.matrix_nil, one_mul,
      LineLayer.matrix_singleton, matrix_adj_condCnot, permUnitary_mul_permUnitary]
    congr 1; apply Equiv.ext; intro x; funext q
    simp only [Equiv.trans_apply, classicalCnotInitPerm, invPerm_apply]
    by_cases hq : q = ⟨4 * m + 1, by omega⟩
    · subst hq
      have h0 : ¬((4 * m) / 4 < m ∧ (4 * m) % 4 = 1) := by omega
      have hdiv : (4 * m + 1) / 4 = m := by omega
      simp only [Function.update_self, h0, ↓reduceDIte, hdiv]
      rw [dite_eq_right (by omega : ¬(m < m ∧ (4 * m + 1) % 4 = 1)),
        dite_eq_left (by omega : m < m + 1 ∧ (4 * m + 1) % 4 = 1)]
    · rw [Function.update_of_ne hq]
      by_cases hlt : q.val / 4 < m ∧ q.val % 4 = 1
      · have hlt' : q.val / 4 < m + 1 ∧ q.val % 4 = 1 := ⟨by omega, hlt.2⟩
        simp only [hlt, hlt']
      · have hlt' : ¬(q.val / 4 < m + 1 ∧ q.val % 4 = 1) := by
          rintro ⟨h1, h2⟩
          by_cases he : q.val / 4 = m
          · exact hq (Fin.ext (by dsimp only; omega))
          · exact hlt ⟨by omega, h2⟩
        simp only [hlt, hlt', ↓reduceDIte]

/-- `4n`-qubit register layout equivalence: each 4-qubit block `k` holds `(A_k, B_k, X_k, w_k)` on
wires `(4k, 4k+1, 4k+2, 4k+3)`. -/
@[expose] def layout4nEquiv (n : ℕ) :
    (Fin (4 * n) → Bool) ≃ (Fin n → Bool) × (Fin n → Bool × Bool × Bool) where
  toFun x :=
    (fun k => x ⟨4 * k.val, by omega⟩,
     fun k => (x ⟨4 * k.val + 1, by omega⟩, x ⟨4 * k.val + 2, by omega⟩,
               x ⟨4 * k.val + 3, by omega⟩))
  invFun p q :=
    let k : Fin n := ⟨q.val / 4, by omega⟩
    match q.val % 4 with
    | 0 => p.1 k
    | 1 => (p.2 k).1
    | 2 => (p.2 k).2.1
    | _ => (p.2 k).2.2
  left_inv x := by
    funext q
    have hq4 : q.val % 4 < 4 := Nat.mod_lt _ (by decide)
    have hd : 4 * (q.val / 4) + q.val % 4 = q.val := Nat.div_add_mod q.val 4
    dsimp only
    rcases (show q.val % 4 = 0 ∨ q.val % 4 = 1 ∨ q.val % 4 = 2 ∨ q.val % 4 = 3 by omega) with
      h | h | h | h <;> rw [h] <;> exact congrArg x (Fin.ext (by dsimp only; omega))
  right_inv p := by
    rcases p with ⟨a, b⟩
    apply Prod.ext
    · funext k; dsimp only
      have h0 : (4 * k.val) % 4 = 0 := Nat.mul_mod_right 4 k.val
      have hd : (4 * k.val) / 4 = k.val := Nat.mul_div_right k.val (by decide)
      rw [h0]; exact congrArg a (Fin.ext hd)
    · funext k; dsimp only
      have h1m : (4 * k.val + 1) % 4 = 1 := by omega
      have h1d : (4 * k.val + 1) / 4 = k.val := by omega
      have h2m : (4 * k.val + 2) % 4 = 2 := by omega
      have h2d : (4 * k.val + 2) / 4 = k.val := by omega
      have h3m : (4 * k.val + 3) % 4 = 3 := by omega
      have h3d : (4 * k.val + 3) / 4 = k.val := by omega
      rw [h1m, h2m, h3m]
      refine Prod.ext (congrArg (fun j => (b j).1) (Fin.ext h1d))
        (Prod.ext (congrArg (fun j => (b j).2.1) (Fin.ext h2d))
          (congrArg (fun j => (b j).2.2) (Fin.ext h3d)))

theorem layout4nEquiv_fst (n : ℕ) (x : Fin (4 * n) → Bool) (k : Fin n) :
    (layout4nEquiv n x).1 k = x ⟨4 * k.val, by omega⟩ := by rfl

theorem layout4nEquiv_snd (n : ℕ) (x : Fin (4 * n) → Bool) (k : Fin n) :
    (layout4nEquiv n x).2 k =
      (x ⟨4 * k.val + 1, by omega⟩, x ⟨4 * k.val + 2, by omega⟩,
       x ⟨4 * k.val + 3, by omega⟩) := by rfl

/-- Ancilla qubit set `{4k+1, 4k+2, 4k+3}` (`3n` ancillas `B, X, w`) for `4n`-qubit adders. -/
def classicalAddAncSet (n : ℕ) : Finset (Fin (4 * n)) :=
  Finset.univ.filter fun q => 1 ≤ q.val % 4

theorem mem_classicalAddAncSet_iff (n : ℕ) (q : Fin (4 * n)) :
    q ∈ classicalAddAncSet n ↔ 1 ≤ q.val % 4 := by
  simp [classicalAddAncSet]

/-- Modular addition by a classical constant `c : ZMod (2 ^ n)` on `Fin n → Bool`. -/
@[expose] noncomputable def addConstPerm (n : ℕ) (c : ZMod (2 ^ n)) :
    Equiv.Perm (Fin n → Bool) where
  toFun a := (bitsEquivZMod n).symm (bitsEquivZMod n a + c)
  invFun a := (bitsEquivZMod n).symm (bitsEquivZMod n a - c)
  left_inv a := by simp
  right_inv a := by simp

theorem addConstPerm_apply (n : ℕ) (c : ZMod (2 ^ n)) (a : Fin n → Bool) :
    addConstPerm n c a = (bitsEquivZMod n).symm (bitsEquivZMod n a + c) := by rfl

theorem addConstPerm_symm_apply (n : ℕ) (c : ZMod (2 ^ n)) (a : Fin n → Bool) :
    (addConstPerm n c).symm a = (bitsEquivZMod n).symm (bitsEquivZMod n a - c) := by rfl

/-- Exact `4n`-qubit unitary adding `c` to register `A` in LSB-first physical order
(`A_0, ..., A_{n-1}` at wires `0, 4, ..., 4(n-1)`). -/
noncomputable def addConstLSBOn4n (n : ℕ) (c : ZMod (2 ^ n)) :
    unitaryGroup (Fin (4 * n) → Bool) ℂ :=
  reindexUnitary (layout4nEquiv n) (onFirst (permUnitary (addConstPerm n c)))

/-- Exact `4n`-qubit unitary adding `c` to register `A` in MSB-first physical order
(`A_{n-1}, ..., A_0` at wires `0, 4, ..., 4(n-1)`), matching the pre-QFT meshed layout. -/
noncomputable def addConstMSBOn4n (n : ℕ) (c : ZMod (2 ^ n)) :
    unitaryGroup (Fin (4 * n) → Bool) ℂ :=
  reindexUnitary (layout4nEquiv n)
    (onFirst (bitRevUnitary n * permUnitary (addConstPerm n c) * bitRevUnitary n))

private theorem layout4nEquiv_eq_iff (n : ℕ) (s : Fin n → Bool) (y x : Fin (4 * n) → Bool) :
    ((layout4nEquiv n y).1 = s ∧ (layout4nEquiv n y).2 = (layout4nEquiv n x).2) ↔
    y = fun q => if h : q.val % 4 = 0 then s ⟨q.val / 4, by omega⟩ else x q := by
  constructor
  · rintro ⟨h1, h2⟩
    funext q
    have hq4 : q.val % 4 < 4 := Nat.mod_lt _ (by decide)
    have hd : 4 * (q.val / 4) + q.val % 4 = q.val := Nat.div_add_mod q.val 4
    by_cases h0 : q.val % 4 = 0
    · rw [dite_eq_left h0]
      have hfin : (⟨4 * (q.val / 4), by omega⟩ : Fin (4 * n)) = q :=
        Fin.ext (by dsimp only; omega)
      have h1k : y ⟨4 * (q.val / 4), by omega⟩ = s ⟨q.val / 4, by omega⟩ :=
        congrFun h1 ⟨q.val / 4, by omega⟩
      rwa [hfin] at h1k
    · rw [dite_eq_right h0]
      have h2k := congrFun h2 ⟨q.val / 4, by omega⟩
      rcases (show q.val % 4 = 1 ∨ q.val % 4 = 2 ∨ q.val % 4 = 3 by omega) with h | h | h
      · have hfin : (⟨4 * (q.val / 4) + 1, by omega⟩ : Fin (4 * n)) = q :=
          Fin.ext (by dsimp only; omega)
        have h2k' : y ⟨4 * (q.val / 4) + 1, by omega⟩ = x ⟨4 * (q.val / 4) + 1, by omega⟩ :=
          congrArg Prod.fst h2k
        rwa [hfin] at h2k'
      · have hfin : (⟨4 * (q.val / 4) + 2, by omega⟩ : Fin (4 * n)) = q :=
          Fin.ext (by dsimp only; omega)
        have h2k' : y ⟨4 * (q.val / 4) + 2, by omega⟩ = x ⟨4 * (q.val / 4) + 2, by omega⟩ :=
          congrArg (fun t => t.2.1) h2k
        rwa [hfin] at h2k'
      · have hfin : (⟨4 * (q.val / 4) + 3, by omega⟩ : Fin (4 * n)) = q :=
          Fin.ext (by dsimp only; omega)
        have h2k' : y ⟨4 * (q.val / 4) + 3, by omega⟩ = x ⟨4 * (q.val / 4) + 3, by omega⟩ :=
          congrArg (fun t => t.2.2) h2k
        rwa [hfin] at h2k'
  · intro hy; subst hy
    refine ⟨funext fun k => ?_, funext fun k => ?_⟩
    · change (if h : (4 * k.val) % 4 = 0 then s ⟨(4 * k.val) / 4, by omega⟩ else _) = s k
      have h0 : (4 * k.val) % 4 = 0 := Nat.mul_mod_right 4 k.val
      have hd : (4 * k.val) / 4 = k.val := Nat.mul_div_right k.val (by decide)
      rw [dite_eq_left h0]; exact congrArg s (Fin.ext hd)
    · refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · change (if h : (4 * k.val + 1) % 4 = 0 then _ else _) = _; exact dite_eq_right (by omega)
      · change (if h : (4 * k.val + 2) % 4 = 0 then _ else _) = _; exact dite_eq_right (by omega)
      · change (if h : (4 * k.val + 3) % 4 = 0 then _ else _) = _; exact dite_eq_right (by omega)

theorem addConstLSBOn4n_apply (n : ℕ) (c : ZMod (2 ^ n)) (y x : Fin (4 * n) → Bool) :
    (addConstLSBOn4n n c : Matrix _ _ ℂ) y x =
      if y = fun q =>
          if h : q.val % 4 = 0 then
            addConstPerm n c (fun k => x ⟨4 * k.val, by omega⟩) ⟨q.val / 4, by omega⟩
          else x q then 1 else 0 := by
  rw [addConstLSBOn4n, reindexUnitary_apply, Cslib.Quantum.coe_onFirst,
    Matrix.kroneckerMap_apply, permUnitary_apply, Matrix.one_apply]
  set s : Fin n → Bool := addConstPerm n c (fun k => x ⟨4 * k.val, by omega⟩)
  have hiff := layout4nEquiv_eq_iff n s y x
  change ((if (layout4nEquiv n y).1 = s then (1 : ℂ) else 0) *
      if (layout4nEquiv n y).2 = (layout4nEquiv n x).2 then 1 else 0) =
    if y = fun q => if h : q.val % 4 = 0 then s ⟨q.val / 4, by omega⟩ else x q then 1 else 0
  by_cases hc : y = fun q => if h : q.val % 4 = 0 then s ⟨q.val / 4, by omega⟩ else x q
  · obtain ⟨h1, h2⟩ := hiff.mpr hc
    rw [ite_eq_left h1, ite_eq_left h2, mul_one, ite_eq_left hc]
  · rw [ite_eq_right hc]
    by_cases h1 : (layout4nEquiv n y).1 = s
    · rw [ite_eq_left h1, ite_eq_right fun h2 => hc (hiff.mp ⟨h1, h2⟩), mul_zero]
    · rw [ite_eq_right h1, zero_mul]

theorem addConstMSBOn4n_apply (n : ℕ) (c : ZMod (2 ^ n)) (y x : Fin (4 * n) → Bool) :
    (addConstMSBOn4n n c : Matrix _ _ ℂ) y x =
      if y = fun q =>
          if h : q.val % 4 = 0 then
            bitRev n (addConstPerm n c (bitRev n (fun k => x ⟨4 * k.val, by omega⟩)))
              ⟨q.val / 4, by omega⟩
          else x q then 1 else 0 := by
  rw [addConstMSBOn4n, reindexUnitary_apply, Cslib.Quantum.coe_onFirst,
    Matrix.kroneckerMap_apply, Matrix.one_apply]
  set s : Fin n → Bool := bitRev n (addConstPerm n c (bitRev n (fun k => x ⟨4 * k.val, by omega⟩)))
  have hbr : ((bitRevUnitary n * permUnitary (addConstPerm n c) * bitRevUnitary n :
      unitaryGroup _ ℂ) : Matrix _ _ ℂ) (layout4nEquiv n y).1 (layout4nEquiv n x).1 =
      if (layout4nEquiv n y).1 = s then 1 else 0 := by
    rw [Submonoid.coe_mul, Submonoid.coe_mul, Matrix.mul_apply,
      Finset.sum_eq_single (bitRev n (layout4nEquiv n x).1)]
    · rw [Matrix.mul_apply, Finset.sum_eq_single (bitRev n (layout4nEquiv n y).1)]
      · rw [bitRevUnitary_apply, bitRevUnitary_apply, permUnitary_apply,
          ite_eq_left (bitRev_involutive n _).symm, ite_eq_left rfl, one_mul, mul_one]
        refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
        · have h' := congrArg (bitRev n) h; rwa [bitRev_involutive n] at h'
        · rw [h, bitRev_involutive n]; rfl
      · intro z _ hz
        rw [bitRevUnitary_apply, ite_eq_right (fun h => hz (by rw [h, bitRev_involutive n])),
          zero_mul]
      · simp
    · intro z _ hz; rw [bitRevUnitary_apply, ite_eq_right hz, mul_zero]
    · simp
  rw [hbr]
  have hiff := layout4nEquiv_eq_iff n s y x
  change ((if (layout4nEquiv n y).1 = s then (1 : ℂ) else 0) *
      if (layout4nEquiv n y).2 = (layout4nEquiv n x).2 then 1 else 0) =
    if y = fun q => if h : q.val % 4 = 0 then s ⟨q.val / 4, by omega⟩ else x q then 1 else 0
  by_cases hc : y = fun q => if h : q.val % 4 = 0 then s ⟨q.val / 4, by omega⟩ else x q
  · obtain ⟨h1, h2⟩ := hiff.mpr hc
    rw [ite_eq_left h1, ite_eq_left h2, mul_one, ite_eq_left hc]
  · rw [ite_eq_right hc]
    by_cases h1 : (layout4nEquiv n y).1 = s
    · rw [ite_eq_left h1, ite_eq_right fun h2 => hc (hiff.mp ⟨h1, h2⟩), mul_zero]
    · rw [ite_eq_right h1, zero_mul]

theorem addConstLSBOn4n_preservesAncZero (n : ℕ) (c : ZMod (2 ^ n)) :
    DynamicLineCircuit.PreservesAncZero (classicalAddAncSet n) (addConstLSBOn4n n c) := by
  rw [DynamicLineCircuit.preservesAncZero_iff]
  intro y x hx ⟨a, ha, hya⟩
  rw [addConstLSBOn4n_apply, ite_eq_right]
  intro hy
  have hmod : 1 ≤ a.val % 4 := (mem_classicalAddAncSet_iff n a).mp ha
  have hya' : y a = x a := by
    have := congrFun hy a; rw [dite_eq_right (by omega)] at this; exact this
  rw [hya', hx a ha] at hya
  exact Bool.false_ne_true hya

theorem addConstMSBOn4n_preservesAncZero (n : ℕ) (c : ZMod (2 ^ n)) :
    DynamicLineCircuit.PreservesAncZero (classicalAddAncSet n) (addConstMSBOn4n n c) := by
  rw [DynamicLineCircuit.preservesAncZero_iff]
  intro y x hx ⟨a, ha, hya⟩
  rw [addConstMSBOn4n, reindexUnitary_apply, Cslib.Quantum.coe_onFirst, Matrix.kroneckerMap_apply,
    Matrix.one_apply, ite_eq_right, mul_zero]
  intro h2
  have hmod : 1 ≤ a.val % 4 := (mem_classicalAddAncSet_iff n a).mp ha
  have hq4 : a.val % 4 < 4 := Nat.mod_lt _ (by decide)
  have hd : 4 * (a.val / 4) + a.val % 4 = a.val := Nat.div_add_mod a.val 4
  have h2k := congrFun h2 ⟨a.val / 4, by omega⟩
  have hya' : y a = x a := by
    rcases (show a.val % 4 = 1 ∨ a.val % 4 = 2 ∨ a.val % 4 = 3 by omega) with h | h | h
    · have hfin : (⟨4 * (a.val / 4) + 1, by omega⟩ : Fin (4 * n)) = a :=
        Fin.ext (by dsimp only; omega)
      rw [← hfin]; exact congrArg Prod.fst h2k
    · have hfin : (⟨4 * (a.val / 4) + 2, by omega⟩ : Fin (4 * n)) = a :=
        Fin.ext (by dsimp only; omega)
      rw [← hfin]; exact congrArg (fun t => t.2.1) h2k
    · have hfin : (⟨4 * (a.val / 4) + 3, by omega⟩ : Fin (4 * n)) = a :=
        Fin.ext (by dsimp only; omega)
      rw [← hfin]; exact congrArg (fun t => t.2.2) h2k
  rw [hya', hx a ha] at hya
  exact Bool.false_ne_true hya

/-- Logarithmic-depth `4n`-qubit 1D dynamic circuit adding a classical constant `c : ZMod (2 ^ n)`
in LSB-first physical wire order (`A_0, ..., A_{n-1}` at `0, 4, ..., 4(n-1)`). -/
noncomputable def classicalAddDynamicCircuit (n : ℕ) (c : ZMod (2 ^ n)) :
    DynamicLineCircuit (4 * n) :=
  let m := n - 1
  let hm : m ≤ n := Nat.sub_le n 1
  let cMask : ℕ → Bool := extBits ((bitsEquivZMod n).symm c)
  let cCnot := DynamicLineCircuit.ofLineCircuit (classicalCnotInitCircuit n m hm cMask)
  let cNotCAll := DynamicLineCircuit.ofLineCircuit
    [blockNotLayer (n := n) (s := 4) (by decide) n le_rfl cMask]
  let cNotCM := DynamicLineCircuit.ofLineCircuit
    [blockNotLayer (n := n) (s := 4) (by decide) m hm cMask]
  let cTree := carryTreeCoreDynamic (n := n) (s := 4) (by decide) m hm 1 0 2
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let cTreeInv := carryTreeCoreInvDynamic (n := n) (s := 4) (by decide) m hm 1 0 2
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let cSum := DynamicLineCircuit.ofLineCircuit
    (sumCarryCnotCircuit (n := n) (s := 4) m le_rfl 1 (by decide) (by decide))
  let cNotM := DynamicLineCircuit.ofLineCircuit
    [blockNotLayer (n := n) (s := 4) (by decide) m hm (fun _ => true)]
  DynamicLineCircuit.seqList
    [cCnot, cNotCAll, cTree, cSum, cNotM, cNotCM, cTreeInv, cNotCM, cCnot, cNotM]

theorem classicalAddDynamicCircuit_depth_le (n : ℕ) (c : ZMod (2 ^ n)) :
    (classicalAddDynamicCircuit n c).depth ≤ 3032 * Nat.log 2 n + 19 := by
  unfold classicalAddDynamicCircuit
  dsimp only
  simp only [DynamicLineCircuit.seqList_cons, DynamicLineCircuit.seqList_nil,
    DynamicLineCircuit.depth_seq, DynamicLineCircuit.depth_ofLineCircuit,
    LineCircuit.depth_cons, LineCircuit.depth_nil]
  have hCnot := depth_classicalCnotInitCircuit_le n (n - 1) (Nat.sub_le n 1)
    (extBits ((bitsEquivZMod n).symm c))
  have hSum := depth_sumCarryCnotCircuit_le (n := n) (s := 4) (n - 1) le_rfl 1
    (by decide) (by decide)
  have hTree := carryTreeCoreDynamic_depth_le (n := n) (s := 4) (by decide) (n - 1)
    (Nat.sub_le n 1) 1 0 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hTreeInv := carryTreeCoreInvDynamic_depth_le (n := n) (s := 4) (by decide) (n - 1)
    (Nat.sub_le n 1) 1 0 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hlog : Nat.log 2 (n - 1) ≤ Nat.log 2 n := Nat.log_mono_right (Nat.sub_le n 1)
  omega

theorem classicalAddDynamicCircuit_implementsUnitary (n : ℕ) (c : ZMod (2 ^ n)) :
    (classicalAddDynamicCircuit n c).ImplementsUnitary (classicalAddAncSet n)
      (addConstLSBOn4n n c) := by
  set m := n - 1
  have hm : m ≤ n := Nat.sub_le n 1
  let cBits : Fin n → Bool := (bitsEquivZMod n).symm c
  let cMask : ℕ → Bool := extBits cBits
  let σ1 := classicalCnotInitPerm n m cMask
  let σ2 := blockNotPerm (n := n) (s := 4) n cMask
  let σ6 := blockNotPerm (n := n) (s := 4) m cMask
  let σT := layersPerm (carryTreeLayers (n := n) (s := 4) m hm 1 0 2
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  let σ4 := sumCarryCnotPerm (n := n) (s := 4) m 1 (by decide) (by decide)
  let σ5 := blockNotPerm (n := n) (s := 4) m (fun _ => true)
  let bus := busAncSet 4 n (by decide)
  have hbus_sub : bus ⊆ classicalAddAncSet n := by
    intro q hq
    rw [mem_busAncSet_iff] at hq
    obtain ⟨k, rfl⟩ := hq
    rw [mem_classicalAddAncSet_iff]; dsimp only; omega
  have hpres_of_mod : ∀ (σ : Equiv.Perm (Fin (4 * n) → Bool)),
      (∀ x q, q.val % 4 = 3 → σ x q = x q) →
      DynamicLineCircuit.PreservesAncZero bus (permUnitary σ) := by
    intro σ hfix
    refine preservesAncZero_permUnitary bus σ fun x hx a ha => ?_
    have h3 : a.val % 4 = 3 := by
      rw [mem_busAncSet_iff] at ha; obtain ⟨k, rfl⟩ := ha; dsimp only; omega
    rw [hfix x a h3, hx a ha]
  have hseq := DynamicLineCircuit.implementsUnitary_seqList bus
    [ (DynamicLineCircuit.ofLineCircuit (classicalCnotInitCircuit n m hm cMask), permUnitary σ1),
      (DynamicLineCircuit.ofLineCircuit
        [blockNotLayer (n := n) (s := 4) (by decide) n le_rfl cMask], permUnitary σ2),
      (carryTreeCoreDynamic (n := n) (s := 4) (by decide) m hm 1 0 2
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), permUnitary σT),
      (DynamicLineCircuit.ofLineCircuit
        (sumCarryCnotCircuit (n := n) (s := 4) m le_rfl 1 (by decide) (by decide)), permUnitary σ4),
      (DynamicLineCircuit.ofLineCircuit
        [blockNotLayer (n := n) (s := 4) (by decide) m hm (fun _ => true)], permUnitary σ5),
      (DynamicLineCircuit.ofLineCircuit
        [blockNotLayer (n := n) (s := 4) (by decide) m hm cMask], permUnitary σ6),
      (carryTreeCoreInvDynamic (n := n) (s := 4) (by decide) m hm 1 0 2
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        permUnitary σT.symm),
      (DynamicLineCircuit.ofLineCircuit
        [blockNotLayer (n := n) (s := 4) (by decide) m hm cMask], permUnitary σ6),
      (DynamicLineCircuit.ofLineCircuit (classicalCnotInitCircuit n m hm cMask), permUnitary σ1),
      (DynamicLineCircuit.ofLineCircuit
        [blockNotLayer (n := n) (s := 4) (by decide) m hm (fun _ => true)], permUnitary σ5) ]
    (by
      have hnot_imp : ∀ (k : ℕ) (hk : k ≤ n) (mask : ℕ → Bool),
          (DynamicLineCircuit.ofLineCircuit
            [blockNotLayer (n := n) (s := 4) (by decide) k hk mask]).ImplementsUnitary bus
            (permUnitary (blockNotPerm (n := n) (s := 4) k mask)) := fun k hk mask => by
        rw [← matrix_blockNotLayer (n := n) (s := 4) (by decide) k hk mask,
          ← one_mul (blockNotLayer _ _ _ _).matrix, ← LineCircuit.matrix_nil,
          ← LineCircuit.matrix_cons]
        exact DynamicLineCircuit.implementsUnitary_ofLineCircuit _ _
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [← matrix_classicalCnotInitCircuit]
        exact DynamicLineCircuit.implementsUnitary_ofLineCircuit _ _
      · exact hnot_imp n le_rfl cMask
      · exact carryTreeCoreDynamic_implementsUnitary (by decide) m hm 1 0 2 _ _ _ _ _ _
      · rw [← matrix_sumCarryCnotCircuit]
        exact DynamicLineCircuit.implementsUnitary_ofLineCircuit _ _
      · exact hnot_imp m hm (fun _ => true)
      · exact hnot_imp m hm cMask
      · exact carryTreeCoreInvDynamic_implementsUnitary (by decide) m hm 1 0 2 _ _ _ _ _ _
      · exact hnot_imp m hm cMask
      · rw [← matrix_classicalCnotInitCircuit]
        exact DynamicLineCircuit.implementsUnitary_ofLineCircuit _ _
      · exact hnot_imp m hm (fun _ => true))
    (by
      have hnot_pres : ∀ (k : ℕ) (mask : ℕ → Bool),
          DynamicLineCircuit.PreservesAncZero bus
            (permUnitary (blockNotPerm (n := n) (s := 4) k mask)) := fun k mask =>
        hpres_of_mod _ fun x q hq => by rw [blockNotPerm_apply]; exact ite_eq_right (by omega)
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hpres_of_mod σ1 fun x q hq => by
          simp only [σ1, classicalCnotInitPerm, invPerm_apply]; exact dite_eq_right (by omega)
      · exact hnot_pres n cMask
      · exact preservesAncZero_permUnitary bus σT fun x hx a ha => by
          rw [layersPerm_preserves_busAnc (by decide) _ x a ha, hx a ha]
      · exact hpres_of_mod σ4 fun x q hq => by
          simp only [σ4, sumCarryCnotPerm_apply]; exact dite_eq_right (by omega)
      · exact hnot_pres m (fun _ => true)
      · exact hnot_pres m cMask
      · exact preservesAncZero_permUnitary bus σT.symm fun x hx a ha => by
          rw [← layersPerm_reverse, layersPerm_preserves_busAnc (by decide) _ x a ha, hx a ha]
      · exact hnot_pres m cMask
      · exact hpres_of_mod σ1 fun x q hq => by
          simp only [σ1, classicalCnotInitPerm, invPerm_apply]; exact dite_eq_right (by omega)
      · exact hnot_pres m (fun _ => true))
  have hseq_anc := hseq.mono_anc hbus_sub
  refine hseq_anc.congr_on_ancZero fun y x hx => ?_
  simp only [List.foldr_cons, List.foldr_nil, one_mul, permUnitary_mul_permUnitary,
    permUnitary_apply, addConstLSBOn4n_apply]
  have htotal :
      σ5 (σ1 (σ6 (σT.symm (σ6 (σ5 (σ4 (σT (σ2 (σ1 x))))))))) =
        fun q =>
          if h : q.val % 4 = 0 then
            addConstPerm n c (fun k => x ⟨4 * k.val, by omega⟩) ⟨q.val / 4, by omega⟩
          else x q := by
    let a : Fin n → Bool := fun k => x ⟨4 * k.val, by omega⟩
    let aExt := extBits a
    let s : Fin n → Bool := fun k => a k ^^ cBits k ^^ rippleCarry aExt cMask k.val
    have hs_eq : s = addConstPerm n c a := by
      dsimp only [addConstPerm]
      refine (Equiv.eq_symm_apply (bitsEquivZMod n)).mpr ?_
      have h := bitsEquivZMod_add_eq a cBits
      simpa [cBits, cMask, aExt, s] using h
    have hx_anc : ∀ q : Fin (4 * n), 1 ≤ q.val % 4 → x q = false :=
      fun q hq => hx q ((mem_classicalAddAncSet_iff n q).mpr hq)
    have hcmask_lt : ∀ k : ℕ, (hk : k < n) → cMask k = cBits ⟨k, hk⟩ := fun k hk =>
      extBits_of_lt cBits hk
    set x1 := σ1 x
    set x2 := σ2 x1
    have hx2_spec : ∀ q : Fin (4 * n),
        x2 q =
          if h0 : q.val % 4 = 0 then a ⟨q.val / 4, by omega⟩ ^^ cBits ⟨q.val / 4, by omega⟩
          else if h1 : q.val / 4 < m ∧ q.val % 4 = 1 then
            a ⟨q.val / 4, by omega⟩ && cBits ⟨q.val / 4, by omega⟩
          else false := by
      intro q
      have hq4 : q.val % 4 < 4 := Nat.mod_lt _ (by decide)
      have hd : 4 * (q.val / 4) + q.val % 4 = q.val := Nat.div_add_mod q.val 4
      simp only [x2, x1, σ2, σ1, blockNotPerm_apply, classicalCnotInitPerm, invPerm_apply]
      by_cases h0 : q.val % 4 = 0
      · have hq0 : (⟨4 * (q.val / 4), by omega⟩ : Fin (4 * n)) = q := Fin.ext (by dsimp only; omega)
        have hlt : q.val / 4 < n := by omega
        rw [dite_eq_left h0, dite_eq_right (by omega), hcmask_lt _ hlt]
        cases cBits ⟨q.val / 4, hlt⟩ <;> simp [hlt, h0, a, hq0]
      · rw [dite_eq_right h0, ite_eq_right (by omega)]
        by_cases h1 : q.val / 4 < m ∧ q.val % 4 = 1
        · rw [dite_eq_left h1, dite_eq_left h1, hx_anc q (by omega), Bool.false_xor,
            hcmask_lt _ (by omega)]
        · rw [dite_eq_right h1, dite_eq_right h1, hx_anc q (by omega)]
    have hx3_eq : σT x2 =
        fun q => if h : q.val / 4 < m ∧ q.val % 4 = 1 then
          rippleCarry aExt cMask (q.val / 4 + 1) else x2 q := by
      have hspec := carryTreeLayers_perm_spec (n := n) (s := 4) m hm 1 0 2
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (fun i => aExt i && cMask i) (fun i => aExt i ^^ cMask i)
        (fun i => by cases aExt i <;> cases cMask i <;> decide)
        x2
        (fun k hk => by
          rw [hx2_spec]
          simp only [BlockToffoliSpec.wire_val, aExt, cMask, extBits_apply]
          have hdiv : (4 * k + 1) / 4 = k := by omega
          have hmod : (4 * k + 1) % 4 = 1 := by omega
          simp [hdiv, hmod, hk, lt_of_lt_of_le hk hm])
        (fun k hk => by
          rw [hx2_spec]
          simp only [BlockToffoliSpec.wire_val, aExt, cMask, extBits_apply]
          have hdiv : (4 * k) / 4 = k := by omega
          have hmod : (4 * k) % 4 = 0 := by omega
          simp [hdiv, hmod, lt_of_lt_of_le hk hm])
        (fun k hk => by
          rw [hx2_spec]
          simp only [BlockToffoliSpec.wire_val]
          have hmod : (4 * k + 2) % 4 = 2 := by omega
          simp [hmod])
      funext q
      change layersPerm _ x2 q = _
      rw [hspec]; dsimp only
      split_ifs with h
      · exact intGen_zero_eq_rippleCarry aExt cMask (q.val / 4 + 1)
      · rfl
    set x3 := σT x2
    set x4 := σ4 x3
    set x5 := σ5 x4
    set x6 := σ6 x5
    have hx4_spec : ∀ q : Fin (4 * n),
        x4 q =
          if h0 : q.val % 4 = 0 then s ⟨q.val / 4, by omega⟩
          else if h1 : q.val / 4 < m ∧ q.val % 4 = 1 then rippleCarry aExt cMask (q.val / 4 + 1)
          else false := by
      intro q
      simp only [x4, σ4, sumCarryCnotPerm_apply]
      by_cases h0 : q.val % 4 = 0
      · rw [dite_eq_left h0]
        by_cases hpos : 0 < q.val / 4
        · have hcond : 0 < q.val / 4 ∧ q.val / 4 - 1 < m ∧ q.val % 4 = 0 := ⟨hpos, by omega, h0⟩
          rw [dite_eq_left hcond]
          rw [hx3_eq]; dsimp only
          have hsrc : (4 * (q.val / 4 - 1) + 1) / 4 < m ∧ (4 * (q.val / 4 - 1) + 1) % 4 = 1 := by
            omega
          have hdiv : (4 * (q.val / 4 - 1) + 1) / 4 + 1 = q.val / 4 := by omega
          rw [dite_eq_right (by omega), dite_eq_left hsrc, hdiv, hx2_spec]
          simp only [h0, ↓reduceDIte, s]
        · have hqz : q.val / 4 = 0 := by omega
          rw [dite_eq_right (by omega)]
          rw [hx3_eq]; dsimp only
          rw [dite_eq_right (by omega), hx2_spec]
          simp only [h0, ↓reduceDIte, s, hqz, rippleCarry_zero, Bool.xor_false]
      · rw [dite_eq_right (by omega)]
        rw [hx3_eq]; dsimp only
        by_cases h1 : q.val / 4 < m ∧ q.val % 4 = 1
        · rw [dite_eq_left h1]; simp [h1]
        · rw [dite_eq_right h1, hx2_spec]; simp [h0, h1]
    let xPre7 : Fin (4 * n) → Bool := fun q =>
      if h0 : q.val % 4 = 0 then
        if q.val / 4 < m then !s ⟨q.val / 4, by omega⟩ ^^ cBits ⟨q.val / 4, by omega⟩
        else s ⟨q.val / 4, by omega⟩
      else if h1 : q.val / 4 < m ∧ q.val % 4 = 1 then
        !s ⟨q.val / 4, by omega⟩ && cBits ⟨q.val / 4, by omega⟩
      else false
    have hx6_eq : x6 = σT xPre7 := by
      have hspec := carryTreeLayers_perm_spec (n := n) (s := 4) m hm 1 0 2
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (fun i => !(aExt i ^^ cMask i ^^ rippleCarry aExt cMask i) && cMask i)
        (fun i => !(aExt i ^^ cMask i ^^ rippleCarry aExt cMask i) ^^ cMask i)
        (fun i => by
          cases aExt i <;> cases cMask i <;> cases rippleCarry aExt cMask i <;> decide)
        xPre7
        (fun k hk => by
          simp only [xPre7, BlockToffoliSpec.wire_val, s, aExt, cMask, extBits_apply]
          have hdiv : (4 * k + 1) / 4 = k := by omega
          have hmod : (4 * k + 1) % 4 = 1 := by omega
          simp [hdiv, hmod, hk, lt_of_lt_of_le hk hm])
        (fun k hk => by
          simp only [xPre7, BlockToffoliSpec.wire_val, s, aExt, cMask, extBits_apply]
          have hdiv : (4 * k) / 4 = k := by omega
          have hmod : (4 * k) % 4 = 0 := by omega
          simp [hdiv, hmod, hk, lt_of_lt_of_le hk hm])
        (fun k hk => by
          simp only [xPre7, BlockToffoliSpec.wire_val]
          have hmod : (4 * k + 2) % 4 = 2 := by omega
          simp [hmod])
      funext q
      change x6 q = layersPerm _ xPre7 q
      rw [hspec]; dsimp only
      simp only [x6, x5, σ6, σ5, blockNotPerm_apply, and_true]
      by_cases h0 : q.val % 4 = 0
      · rw [dite_eq_right (show ¬(q.val / 4 < m ∧ q.val % 4 = 1) by omega)]
        dsimp only [xPre7]; rw [dite_eq_left h0]
        by_cases hlt : q.val / 4 < m
        · rw [hcmask_lt _ (by omega)]
          cases cBits ⟨q.val / 4, by omega⟩ <;> simp [hlt, h0, hx4_spec]
        · rw [ite_eq_right (show ¬(q.val / 4 < m ∧ q.val % 4 = 0 ∧ cMask (q.val / 4) = true) from
              fun h => hlt h.1),
            ite_eq_right (show ¬(q.val / 4 < m ∧ q.val % 4 = 0) from fun h => hlt h.1),
            ite_eq_right hlt, hx4_spec, dite_eq_left h0]
      · by_cases h1 : q.val / 4 < m ∧ q.val % 4 = 1
        · rw [dite_eq_left h1,
            ite_eq_right (show ¬(q.val / 4 < m ∧ q.val % 4 = 0 ∧ cMask (q.val / 4) = true) by
              omega),
            ite_eq_right (show ¬(q.val / 4 < m ∧ q.val % 4 = 0) by omega),
            hx4_spec, dite_eq_right h0, dite_eq_left h1]
          rw [intGen_zero_eq_rippleCarry, rippleCarry_not_sum_eq]
        · rw [dite_eq_right h1,
            ite_eq_right (show ¬(q.val / 4 < m ∧ q.val % 4 = 0 ∧ cMask (q.val / 4) = true) by
              omega),
            ite_eq_right (show ¬(q.val / 4 < m ∧ q.val % 4 = 0) by omega),
            hx4_spec]
          simp [xPre7, h0, h1]
    have hx7 : σT.symm x6 = xPre7 := by rw [hx6_eq, Equiv.symm_apply_apply]
    change σ5 (σ1 (σ6 (σT.symm x6))) =
      fun q => if h : q.val % 4 = 0 then addConstPerm n c a ⟨q.val / 4, by omega⟩ else x q
    rw [hx7, ← hs_eq]
    funext q
    simp only [σ5, σ1, σ6, blockNotPerm_apply, classicalCnotInitPerm, invPerm_apply, and_true]
    by_cases h0 : q.val % 4 = 0
    · rw [dite_eq_left h0]
      by_cases hlt : q.val / 4 < m
      · rw [ite_eq_left (show q.val / 4 < m ∧ q.val % 4 = 0 from ⟨hlt, h0⟩),
          dite_eq_right (show ¬(q.val / 4 < m ∧ q.val % 4 = 1) by omega), hcmask_lt _ (by omega)]
        dsimp only [xPre7]
        rw [dite_eq_left h0, ite_eq_left hlt]
        cases cBits ⟨q.val / 4, by omega⟩ <;> simp [hlt, h0]
      · rw [ite_eq_right (show ¬(q.val / 4 < m ∧ q.val % 4 = 0) from fun h => hlt h.1),
          dite_eq_right (show ¬(q.val / 4 < m ∧ q.val % 4 = 1) by omega),
          ite_eq_right (show ¬(q.val / 4 < m ∧ q.val % 4 = 0 ∧ cMask (q.val / 4) = true) from
            fun h => hlt h.1)]
        simp [xPre7, hlt, h0]
    · rw [dite_eq_right h0, ite_eq_right (by omega)]
      by_cases h1 : q.val / 4 < m ∧ q.val % 4 = 1
      · have h0d : (4 * (q.val / 4)) / 4 = q.val / 4 := by omega
        have h0r : (4 * (q.val / 4)) % 4 = 0 := by omega
        have h0m : (4 * (q.val / 4)) / 4 < m := by omega
        have h0eq : (⟨(4 * (q.val / 4)) / 4, by omega⟩ : Fin n) = ⟨q.val / 4, by omega⟩ :=
          Fin.ext h0d
        have hcm0 : cMask ((4 * (q.val / 4)) / 4) = cBits ⟨q.val / 4, by omega⟩ := by
          rw [h0d, hcmask_lt _ (by omega)]
        have hcm1 : cMask (q.val / 4) = cBits ⟨q.val / 4, by omega⟩ := hcmask_lt _ (by omega)
        rw [dite_eq_left h1, ite_eq_right (by omega), hcm0, hcm1]
        dsimp only [xPre7]
        rw [dite_eq_right h0, dite_eq_left h1, dite_eq_left h0r, ite_eq_left h0m, h0eq,
          hx_anc q (by omega)]
        cases cBits ⟨q.val / 4, by omega⟩ <;> simp [h0r, h1.1]
      · rw [dite_eq_right h1, ite_eq_right (by omega)]
        simp [xPre7, h0, h1, hx_anc q (by omega)]
  change (if y = σ5 (σ1 (σ6 (σT.symm (σ6 (σ5 (σ4 (σT (σ2 (σ1 x))))))))) then 1 else 0) = _
  rw [htotal]

/-- Logarithmic-depth `4n`-qubit 1D dynamic circuit adding a classical constant `c : ZMod (2 ^ n)`
in MSB-first physical wire order (`A_{n-1}, ..., A_0` at `0, 4, ..., 4(n-1)`), built by
conjugating `(classicalAddDynamicCircuit n c).rev` by `blockRev4Circuit n`. -/
noncomputable def classicalAddMSBDynamicCircuit (n : ℕ) (c : ZMod (2 ^ n)) :
    DynamicLineCircuit (4 * n) :=
  (DynamicLineCircuit.ofLineCircuit (blockRev4Circuit n)).seq
    ((classicalAddDynamicCircuit n c).rev.seq
      (DynamicLineCircuit.ofLineCircuit (blockRev4Circuit n)))

theorem classicalAddMSBDynamicCircuit_depth_le (n : ℕ) (c : ZMod (2 ^ n)) :
    (classicalAddMSBDynamicCircuit n c).depth ≤ 3032 * Nat.log 2 n + 35 := by
  unfold classicalAddMSBDynamicCircuit
  rw [DynamicLineCircuit.depth_seq, DynamicLineCircuit.depth_seq,
    DynamicLineCircuit.depth_ofLineCircuit, DynamicLineCircuit.depth_rev]
  have h1 := depth_blockRev4Circuit_le n
  have h2 := classicalAddDynamicCircuit_depth_le n c
  omega

theorem classicalAddMSBDynamicCircuit_implementsUnitary (n : ℕ) (c : ZMod (2 ^ n)) :
    (classicalAddMSBDynamicCircuit n c).ImplementsUnitary (classicalAddAncSet n)
      (addConstMSBOn4n n c) := by
  let P := permUnitary (wirePerm (Fin.revPerm (n := 4 * n)))
  let Q := permUnitary (wirePerm (blockRev4WirePerm n))
  let anc := classicalAddAncSet n
  let ancRev := anc.map Fin.revPerm.toEmbedding
  have hrev_eq : ∀ q : Fin (4 * n), q ∈ ancRev ↔ q.val % 4 ≤ 2 := by
    intro q
    simp only [ancRev, anc, Finset.mem_map, mem_classicalAddAncSet_iff, Equiv.coe_toEmbedding,
      Fin.revPerm_apply]
    constructor
    · rintro ⟨a, ha, rfl⟩
      simp only [Fin.val_rev]; omega
    · intro hq
      refine ⟨q.rev, by simp only [Fin.val_rev]; omega, Fin.rev_rev q⟩
  have hQ_maps_anc : ∀ (E : Type) [Fintype E] [DecidableEq E]
      (ρ : Matrix ((Fin (4 * n) → Bool) × E) ((Fin (4 * n) → Bool) × E) ℂ),
      DynamicLineCircuit.SupportedOnAncZero anc ρ →
      DynamicLineCircuit.SupportedOnAncZero ancRev (unitaryChannel (onFirst (κ := E) Q) ρ) := by
    intro E _ _ ρ hρ
    rw [DynamicLineCircuit.supportedOnAncZero_iff]
    rw [DynamicLineCircuit.supportedOnAncZero_iff] at hρ
    intro p q hpq
    simp only [unitaryChannel_eq_mul, Cslib.Quantum.coe_onFirst, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_eq_zero fun s _ => ?_
    by_cases hp : p.1 = wirePerm (blockRev4WirePerm n) s.1
    · by_cases hq : q.1 = wirePerm (blockRev4WirePerm n) r.1
      · rw [hρ s r]
        · ring
        · rcases hpq with ⟨a, ha, hpa⟩ | ⟨a, ha, hqa⟩
          · refine Or.inl ⟨blockRev4WirePerm n a, ?_, ?_⟩
            · rw [mem_classicalAddAncSet_iff]
              have := (hrev_eq a).mp ha
              simp only [blockRev4WirePerm, invPerm_apply]; omega
            · rw [hp, wirePerm_apply] at hpa; exact hpa
          · refine Or.inr ⟨blockRev4WirePerm n a, ?_, ?_⟩
            · rw [mem_classicalAddAncSet_iff]
              have := (hrev_eq a).mp ha
              simp only [blockRev4WirePerm, invPerm_apply]; omega
            · rw [hq, wirePerm_apply] at hqa; exact hqa
      · rw [permUnitary_apply, permUnitary_apply, ite_eq_right hq, zero_mul, star_zero, mul_zero]
    · rw [permUnitary_apply, ite_eq_right hp, zero_mul, zero_mul, zero_mul]
  have hrev_imp :=
    DynamicLineCircuit.implementsUnitary_rev (classicalAddDynamicCircuit_implementsUnitary n c)
  have hU_eq : Q * (P * addConstLSBOn4n n c * P) * Q = addConstMSBOn4n n c := by
    let τ : Equiv.Perm (Fin (4 * n)) := (blockRev4WirePerm n).trans Fin.revPerm
    have hτ_apply : ∀ q : Fin (4 * n),
        τ q = ⟨4 * (n - 1 - q.val / 4) + q.val % 4, by omega⟩ := fun q => by
      apply Fin.ext
      simp only [τ, Equiv.trans_apply, Fin.revPerm_apply, blockRev4WirePerm,
        invPerm_apply, Fin.val_rev]
      omega
    have hQP : Q * P = permUnitary (wirePerm τ) := by
      change permUnitary (wirePerm (blockRev4WirePerm n)) *
          permUnitary (wirePerm Fin.revPerm) = _
      rw [permUnitary_wirePerm_mul]
    have hPQ' : P * Q = permUnitary (wirePerm τ) := by
      change permUnitary (wirePerm Fin.revPerm) *
          permUnitary (wirePerm (blockRev4WirePerm n)) = _
      rw [permUnitary_wirePerm_mul]
      congr 2; apply Equiv.ext; intro q; apply Fin.ext
      rw [Equiv.trans_apply, hτ_apply]
      simp only [Fin.revPerm_apply, blockRev4WirePerm, invPerm_apply, Fin.val_rev]
      omega
    have hτ_inv : ∀ q : Fin (4 * n), τ (τ q) = q := fun q =>
      Fin.ext (by rw [hτ_apply, hτ_apply]; dsimp only; omega)
    have hreassoc : Q * (P * addConstLSBOn4n n c * P) * Q =
        (Q * P) * addConstLSBOn4n n c * (P * Q) := by simp only [mul_assoc]
    rw [hreassoc, hQP, hPQ']
    apply Subtype.ext; ext y x
    rw [Submonoid.coe_mul, Submonoid.coe_mul, Matrix.mul_apply,
      Finset.sum_eq_single (wirePerm τ x)]
    · rw [Matrix.mul_apply, Finset.sum_eq_single (wirePerm τ y)]
      · rw [permUnitary_apply, permUnitary_apply,
          ite_eq_left (by funext q; rw [wirePerm_apply, wirePerm_apply, hτ_inv]),
          ite_eq_left rfl, one_mul, mul_one]
        rw [addConstLSBOn4n, addConstMSBOn4n, reindexUnitary_apply, reindexUnitary_apply,
          Cslib.Quantum.coe_onFirst, Cslib.Quantum.coe_onFirst, Matrix.kroneckerMap_apply,
          Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.one_apply]
        have h1_eq : ∀ z : Fin (4 * n) → Bool,
            (layout4nEquiv n (wirePerm τ z)).1 = bitRev n (layout4nEquiv n z).1 := fun z => by
          funext k
          change z (τ ⟨4 * k.val, by omega⟩) = z ⟨4 * k.rev.val, by omega⟩
          rw [hτ_apply]; congr 1; apply Fin.ext; dsimp only; simp only [Fin.val_rev]; omega
        have h2_eq : ∀ z : Fin (4 * n) → Bool,
            (layout4nEquiv n (wirePerm τ z)).2 = fun k => (layout4nEquiv n z).2 k.rev := fun z => by
          funext k
          change (z (τ ⟨4 * k.val + 1, by omega⟩), z (τ ⟨4 * k.val + 2, by omega⟩),
              z (τ ⟨4 * k.val + 3, by omega⟩)) =
            (z ⟨4 * k.rev.val + 1, by omega⟩, z ⟨4 * k.rev.val + 2, by omega⟩,
              z ⟨4 * k.rev.val + 3, by omega⟩)
          refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
            (dsimp only; rw [hτ_apply]; congr 1; apply Fin.ext; dsimp only;
             simp only [Fin.val_rev]; omega)
        have h2_iff : (layout4nEquiv n (wirePerm τ y)).2 = (layout4nEquiv n (wirePerm τ x)).2 ↔
            (layout4nEquiv n y).2 = (layout4nEquiv n x).2 := by
          rw [h2_eq, h2_eq]
          constructor <;> intro h <;> funext k
          · simpa using congrFun h k.rev
          · exact congrFun h k.rev
        rw [if_congr h2_iff rfl rfl]
        congr 1
        rw [h1_eq y, h1_eq x]
        have hbr : ((bitRevUnitary n * permUnitary (addConstPerm n c) * bitRevUnitary n :
            unitaryGroup _ ℂ) : Matrix _ _ ℂ) (layout4nEquiv n y).1 (layout4nEquiv n x).1 =
            (permUnitary (addConstPerm n c) : Matrix _ _ ℂ)
              (bitRev n (layout4nEquiv n y).1) (bitRev n (layout4nEquiv n x).1) := by
          rw [Submonoid.coe_mul, Submonoid.coe_mul, Matrix.mul_apply,
            Finset.sum_eq_single (bitRev n (layout4nEquiv n x).1)]
          · rw [Matrix.mul_apply, Finset.sum_eq_single (bitRev n (layout4nEquiv n y).1)]
            · rw [bitRevUnitary_apply, bitRevUnitary_apply,
                ite_eq_left (bitRev_involutive n _).symm, ite_eq_left rfl, one_mul, mul_one]
            · intro z _ hz; rw [bitRevUnitary_apply,
                ite_eq_right (fun h => hz (by rw [h, bitRev_involutive n])), zero_mul]
            · simp
          · intro z _ hz; rw [bitRevUnitary_apply, ite_eq_right hz, mul_zero]
          · simp
        exact hbr.symm
      · intro z _ hz; rw [permUnitary_apply, ite_eq_right (fun h => hz (by
          funext q; rw [h, wirePerm_apply, wirePerm_apply, hτ_inv])), zero_mul]
      · simp
    · intro z _ hz; rw [permUnitary_apply, ite_eq_right hz, mul_zero]
    · simp
  rw [DynamicLineCircuit.implementsUnitary_iff]
  intro E _ _ ρ hρ; unfold classicalAddMSBDynamicCircuit
  rw [DynamicLineCircuit.applyChannelExt_seq, DynamicLineCircuit.applyChannelExt_seq,
    DynamicLineCircuit.applyChannelExt_ofLineCircuit,
    DynamicLineCircuit.applyChannelExt_ofLineCircuit, matrix_blockRev4Circuit]
  rw [DynamicLineCircuit.implementsUnitary_iff] at hrev_imp
  have hmid := hrev_imp E _ (hQ_maps_anc E ρ hρ)
  change unitaryChannel (onFirst (κ := E) Q) ((classicalAddDynamicCircuit n c).rev.applyChannelExt
      (unitaryChannel (onFirst (κ := E) Q) ρ)) = _
  rw [hmid, ← hU_eq]
  simp only [unitaryChannel_eq_mul, Cslib.Quantum.coe_onFirst, Submonoid.coe_mul]
  have hK : ∀ (A B : Matrix (Fin (4 * n) → Bool) (Fin (4 * n) → Bool) ℂ),
      (A * B) ⊗ₖ (1 : Matrix E E ℂ) = (A ⊗ₖ (1 : Matrix E E ℂ)) * (B ⊗ₖ (1 : Matrix E E ℂ)) :=
    fun A B => by rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  conv_rhs =>
    rw [hK (Q.val * (P.val * (addConstLSBOn4n n c).val * P.val)) Q.val,
      hK Q.val (P.val * (addConstLSBOn4n n c).val * P.val),
      Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]; rfl

end Papers.arxiv_2504_20832
