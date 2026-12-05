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

public import Papers.arxiv_2502_13889.Clifford
public import Papers.arxiv_2502_13889.SplitAlgos
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Impossibility Results for 1-Local Clifford Circuits (Section 4.2 Core)

Formalizes the splitting and partial-addressability impossibility results in Section 4.2 of
Guyot–Jaques (`arXiv:2502.13889`):

* Proposition `cor:splitting-h-types` (`main.tex:548-559`): any 1-local Clifford logical operator
  forces the CSS code to split on `U_H`, `U_PH`, and `U_HP`.
* Proposition `prop:no-partial-from-H-type` (`main.tex:563-572`): on a non-splitting CSS code, no
  1-local Clifford circuit implementing a partially addressable unitary uses `H`, `PH`, or `HP`.
* Proposition `prop:no-h-cnot` (`main.tex:576-594`): `H`, `PH`, `HP`, and `CNOT` are not 1-local
  Clifford partially addressable on any non-splitting CSS code (for `CNOT`, on any CSS code).
* Section 4.2 Corollary counterexample (`main.tex:597-604`): the trivial `⟦2, 2, 1⟧` CSS code
  refutes the literal `k / n ≤ 1 / (2d + 1)` rate bound (the sharp repaired bound
  `codeRate Q ≤ 1 / (2 * d - 1)` and Section 4.3 higher Clifford hierarchy results live in
  `CliffordRateHierarchy.lean`).

## Main results

* `clifford_splits_on_H_types` (Proposition `cor:splitting-h-types`).
* `no_partial_addressable_H_type` (Proposition `prop:no-partial-from-H-type`).
* `not_partialAddressable_H_PH_HP`, `not_partialAddressable_CNOT` (Proposition `prop:no-h-cnot`).
* `counterexample_clifford_rate_bound_two_d_plus_one` (Section 4.2 Corollary literal-bound
  counterexample).
-/

public section

namespace Papers.arxiv_2502_13889

open scoped InnerProductSpace Matrix BigOperators
open InformationTheory Coding TauCeti

/-! ### 1. Splitting on Hadamard-type supports (Proposition `cor:splitting-h-types`) -/

section HadamardSplitting

variable {mX mZ ι : Type*} [Fintype mX] [Fintype mZ] [Fintype ι] [DecidableEq ι]

private lemma restrictVec_gateSupport_inter (v : SmallCliffordCircuit ι)
    (K₁ K₂ : Finset SmallClifford) (x : ι → ZMod 2) :
    restrictVec (gateSupport v K₁) (restrictVec (gateSupport v K₂) x) =
      restrictVec (gateSupport v (K₁ ∩ K₂)) x := by
  ext i
  by_cases h1 : v i ∈ K₁ <;> by_cases h2 : v i ∈ K₂ <;>
    simp [restrictVec_apply, mem_gateSupport_iff, h1, h2]

/-- If a CSS code splits on both `h₁` and `h₂`, then it splits on `h₁ ∪ h₂`. -/
theorem cssCodeSplitsOn_union {Q : CSSCode (ZMod 2) mX mZ ι} {h₁ h₂ : Finset ι}
    (hs₁ : CSSCodeSplitsOn Q h₁) (hs₂ : CSSCodeSplitsOn Q h₂) :
    CSSCodeSplitsOn Q (h₁ ∪ h₂) :=
  ⟨hs₁.1.union hs₂.1, hs₁.2.union hs₂.2⟩

/-- **Proposition `cor:splitting-h-types`** (`main.tex:548-559`), direct form for any
`SmallCliffordCircuit v` preserving CSS stabilizers up to phase: the code `Q` splits on `v_H`,
`v_PH`, and `v_HP`. -/
theorem clifford_splits_on_H_types_of_preserves (Q : CSSCode (ZMod 2) mX mZ ι)
    {v : SmallCliffordCircuit ι} (hpres : PreservesStabilizersUpToPhase Q v.toUnitary) :
    CSSCodeSplitsOn Q (gateSupport v {.H}) ∧
    CSSCodeSplitsOn Q (gateSupport v {.PH}) ∧
    CSSCodeSplitsOn Q (gateSupport v {.HP}) := by
  obtain ⟨hAB, hAA, hBA, hBB⟩ := clifford_split_taxonomy_of_preserves Q hpres
  have hX_H : LinearCodeSplitsOn Q.xStabilizer (gateSupport v {.H}) := by
    intro a ha
    have ha1 : restrictVec (gateSupport v {.PH, .H}) a ∈ Q.xStabilizer := hAA a ha
    have ha2 : restrictVec (gateSupport v {.PH, .H}) a ∈ Q.zStabilizer := by
      have := hAB _ ha1
      rw [restrictVec_gateSupport_inter] at this
      have hk : ({.P, .HP, .PH, .H} : Finset SmallClifford) ∩ {.PH, .H} = {.PH, .H} := by decide
      rwa [hk] at this
    have ha3 : restrictVec (gateSupport v {.H}) a ∈ Q.zStabilizer := by
      have := hBB _ ha2
      rw [restrictVec_gateSupport_inter] at this
      have hk : ({.HP, .H} : Finset SmallClifford) ∩ {.PH, .H} = {.H} := by decide
      rwa [hk] at this
    have := hBA _ ha3
    rw [restrictVec_gateSupport_inter] at this
    have hk : ({.HP, .PHP, .PH, .H} : Finset SmallClifford) ∩ {.H} = {.H} := by decide
    rwa [hk] at this
  have hZ_H : LinearCodeSplitsOn Q.zStabilizer (gateSupport v {.H}) := by
    intro b hb
    have hb1 : restrictVec (gateSupport v {.HP, .H}) b ∈ Q.zStabilizer := hBB b hb
    have hb2 : restrictVec (gateSupport v {.HP, .H}) b ∈ Q.xStabilizer := by
      have := hBA _ hb1
      rw [restrictVec_gateSupport_inter] at this
      have hk : ({.HP, .PHP, .PH, .H} : Finset SmallClifford) ∩ {.HP, .H} = {.HP, .H} := by decide
      rwa [hk] at this
    have hb3 : restrictVec (gateSupport v {.H}) b ∈ Q.xStabilizer := by
      have := hAA _ hb2
      rw [restrictVec_gateSupport_inter] at this
      have hk : ({.PH, .H} : Finset SmallClifford) ∩ {.HP, .H} = {.H} := by decide
      rwa [hk] at this
    have := hAB _ hb3
    rw [restrictVec_gateSupport_inter] at this
    have hk : ({.P, .HP, .PH, .H} : Finset SmallClifford) ∩ {.H} = {.H} := by decide
    rwa [hk] at this
  have hX_PH : LinearCodeSplitsOn Q.xStabilizer (gateSupport v {.PH}) := by
    intro a ha
    have hsum : restrictVec (gateSupport v {.PH}) a =
        restrictVec (gateSupport v {.PH, .H}) a + restrictVec (gateSupport v {.H}) a := by
      ext i; cases hvi : v i <;>
        simp [restrictVec_apply, mem_gateSupport_iff, hvi, CharTwo.add_self_eq_zero]
    rw [hsum]; exact Q.xStabilizer.add_mem (hAA a ha) (hX_H a ha)
  have hZ_HP : LinearCodeSplitsOn Q.zStabilizer (gateSupport v {.HP}) := by
    intro b hb
    have hsum : restrictVec (gateSupport v {.HP}) b =
        restrictVec (gateSupport v {.HP, .H}) b + restrictVec (gateSupport v {.H}) b := by
      ext i; cases hvi : v i <;>
        simp [restrictVec_apply, mem_gateSupport_iff, hvi, CharTwo.add_self_eq_zero]
    rw [hsum]; exact Q.zStabilizer.add_mem (hBB b hb) (hZ_H b hb)
  have hX_HP : LinearCodeSplitsOn Q.xStabilizer (gateSupport v {.HP}) := by
    intro a ha
    have ha1 : restrictVec (gateSupport v {.P, .HP, .PH, .H}) a ∈ Q.zStabilizer := hAB a ha
    have ha2 : restrictVec (gateSupport v {.HP, .H}) a ∈ Q.zStabilizer := by
      have := hBB _ ha1
      rw [restrictVec_gateSupport_inter] at this
      have hk : ({.HP, .H} : Finset SmallClifford) ∩ {.P, .HP, .PH, .H} = {.HP, .H} := by decide
      rwa [hk] at this
    have ha3 : restrictVec (gateSupport v {.HP, .H}) a ∈ Q.xStabilizer := by
      have := hBA _ ha2
      rw [restrictVec_gateSupport_inter] at this
      have hk : ({.HP, .PHP, .PH, .H} : Finset SmallClifford) ∩ {.HP, .H} = {.HP, .H} := by decide
      rwa [hk] at this
    have hsum : restrictVec (gateSupport v {.HP}) a =
        restrictVec (gateSupport v {.HP, .H}) a + restrictVec (gateSupport v {.H}) a := by
      ext i; cases hvi : v i <;>
        simp [restrictVec_apply, mem_gateSupport_iff, hvi, CharTwo.add_self_eq_zero]
    rw [hsum]; exact Q.xStabilizer.add_mem ha3 (hX_H a ha)
  have hZ_PH : LinearCodeSplitsOn Q.zStabilizer (gateSupport v {.PH}) := by
    intro b hb
    have hb1 : restrictVec (gateSupport v {.HP, .PHP, .PH, .H}) b ∈ Q.xStabilizer := hBA b hb
    have hb2 : restrictVec (gateSupport v {.PH, .H}) b ∈ Q.xStabilizer := by
      have := hAA _ hb1
      rw [restrictVec_gateSupport_inter] at this
      have hk : ({.PH, .H} : Finset SmallClifford) ∩ {.HP, .PHP, .PH, .H} = {.PH, .H} := by decide
      rwa [hk] at this
    have hb3 : restrictVec (gateSupport v {.PH, .H}) b ∈ Q.zStabilizer := by
      have := hAB _ hb2
      rw [restrictVec_gateSupport_inter] at this
      have hk : ({.P, .HP, .PH, .H} : Finset SmallClifford) ∩ {.PH, .H} = {.PH, .H} := by decide
      rwa [hk] at this
    have hsum : restrictVec (gateSupport v {.PH}) b =
        restrictVec (gateSupport v {.PH, .H}) b + restrictVec (gateSupport v {.H}) b := by
      ext i; cases hvi : v i <;>
        simp [restrictVec_apply, mem_gateSupport_iff, hvi, CharTwo.add_self_eq_zero]
    rw [hsum]; exact Q.zStabilizer.add_mem hb3 (hZ_H b hb)
  exact ⟨⟨hX_H, hZ_H⟩, ⟨hX_PH, hZ_PH⟩, ⟨hX_HP, hZ_HP⟩⟩

/-- **Proposition `cor:splitting-h-types`** (`main.tex:548-559`): if a 1-local Clifford circuit `U`
is a logical operator on `Q`, then its compiled `C_{P,H}` circuit `v` splits `Q` on `v_H`, `v_PH`,
and `v_HP`. -/
theorem clifford_splits_on_H_types (Q : CSSCode (ZMod 2) mX mZ ι)
    {U : UnitaryOp (ZMod 2) ι} (hU_mem : U ∈ oneLocalCliffordSet ι)
    (hU_log : IsLogicalOp (cssCodespace Q) U) :
    ∃ (v : SmallCliffordCircuit ι) (c : ℂ) (hc : ‖c‖ = 1) (a₀ b₀ : ι → ZMod 2),
      U = smulUnitary c hc (compUnitary v.toUnitary (stdQuditPauliUnitary a₀ b₀)) ∧
      CSSCodeSplitsOn Q (gateSupport v {.H}) ∧
      CSSCodeSplitsOn Q (gateSupport v {.PH}) ∧
      CSSCodeSplitsOn Q (gateSupport v {.HP}) := by
  obtain ⟨v, c, hc, a₀, b₀, rfl⟩ := oneLocalClifford_factorization hU_mem
  have hpres := smallClifford_isLogicalOp_imp_preservesUpToPhase Q v c hc a₀ b₀ hU_log
  obtain ⟨hH, hPH, hHP⟩ := clifford_splits_on_H_types_of_preserves Q hpres
  exact ⟨v, c, hc, a₀, b₀, rfl, hH, hPH, hHP⟩

/-- If a `SmallCliffordCircuit v` preserving stabilizers up to phase applies `H`, `PH`, or `HP`
globally (on every physical qubit), then `Q` must be self-dual (`Q.xStabilizer = Q.zStabilizer`)
(`main.tex:652`). -/
theorem selfDual_of_univ_H_type (Q : CSSCode (ZMod 2) mX mZ ι)
    {v : SmallCliffordCircuit ι} (hpres : PreservesStabilizersUpToPhase Q v.toUnitary)
    (huniv : gateSupport v {.H} = Finset.univ ∨
      gateSupport v {.PH} = Finset.univ ∨
      gateSupport v {.HP} = Finset.univ) :
    Q.xStabilizer = Q.zStabilizer := by
  obtain ⟨hAB, _, hBA, _⟩ := clifford_split_taxonomy_of_preserves Q hpres
  have h1 : gateSupport v {.P, .HP, .PH, .H} = Finset.univ := by
    ext i; simp only [mem_gateSupport_iff, Finset.mem_univ, iff_true]
    rcases huniv with h | h | h
    · have hi : v i = .H := by simpa [mem_gateSupport_iff] using Finset.eq_univ_iff_forall.mp h i
      simp [hi]
    · have hi : v i = .PH := by simpa [mem_gateSupport_iff] using Finset.eq_univ_iff_forall.mp h i
      simp [hi]
    · have hi : v i = .HP := by simpa [mem_gateSupport_iff] using Finset.eq_univ_iff_forall.mp h i
      simp [hi]
  have h2 : gateSupport v {.HP, .PHP, .PH, .H} = Finset.univ := by
    ext i; simp only [mem_gateSupport_iff, Finset.mem_univ, iff_true]
    rcases huniv with h | h | h
    · have hi : v i = .H := by simpa [mem_gateSupport_iff] using Finset.eq_univ_iff_forall.mp h i
      simp [hi]
    · have hi : v i = .PH := by simpa [mem_gateSupport_iff] using Finset.eq_univ_iff_forall.mp h i
      simp [hi]
    · have hi : v i = .HP := by simpa [mem_gateSupport_iff] using Finset.eq_univ_iff_forall.mp h i
      simp [hi]
  apply le_antisymm
  · intro a ha; simpa [h1] using hAB a ha
  · intro b hb; simpa [h2] using hBA b hb

end HadamardSplitting

/-! ### 2. Logical Pauli action under conjugation and `placeUnitary` helpers -/

section LogicalPauliBridge

variable {mX mZ ι : Type*} [Fintype mX] [Fintype mZ] [Fintype ι] [DecidableEq ι]

/-- Key bridge lemma: if `G` implements logical unitary `Ubar` up to phase on `B`, `Ubar`
conjugates logical Pauli `(u, w)` to `μ • (u', w')`, and `G` conjugates physical Pauli
`(B.xComb u, B.zComb w)` to `ν • (a', b')`, then `a' + B.xComb u' ∈ Q.xStabilizer` and
`b' + B.zComb w' ∈ Q.zStabilizer`. -/
theorem clifford_logicalAction_pauli_equiv {Q : CSSCode (ZMod 2) mX mZ ι}
    (B : CSSLogicalBasis Q) {G : UnitaryOp (ZMod 2) ι}
    {Ubar : UnitaryOp (ZMod 2) (Fin Q.logicalDim)}
    (hact : HasLogicalActionUpToPhase B G Ubar)
    {u w u' w' : Fin Q.logicalDim → ZMod 2} {a' b' : ι → ZMod 2}
    {μ ν : ℂ} {hμ : ‖μ‖ = 1} {hν : ‖ν‖ = 1}
    (hlog : conjUnitary Ubar (stdQuditPauliUnitary u w) =
      smulUnitary μ hμ (stdQuditPauliUnitary u' w'))
    (hphys : conjUnitary G (stdQuditPauliUnitary (B.xComb u) (B.zComb w)) =
      smulUnitary ν hν (stdQuditPauliUnitary a' b')) :
    a' + B.xComb u' ∈ Q.xStabilizer ∧ b' + B.zComb w' ∈ Q.zStabilizer := by
  obtain ⟨_, c, hc, hG⟩ := hact
  have hc0 : c ≠ 0 := by intro hz; rw [hz, norm_zero] at hc; norm_num at hc
  have hν0 : ν ≠ 0 := by intro hz; rw [hz, norm_zero] at hν; norm_num at hν
  have hG_symm : ∀ ψ : QuditSpace (ZMod 2) (Fin Q.logicalDim),
      G.symm (B.encode ψ : QuditSpace (ZMod 2) ι) =
        c⁻¹ • (B.encode (Ubar.symm ψ) : QuditSpace (ZMod 2) ι) := by
    intro ψ
    have h1 := hG (Ubar.symm ψ)
    simp only [LinearIsometryEquiv.apply_symm_apply] at h1
    have h2 := congrArg (fun v ↦ c⁻¹ • G.symm v) h1
    simp only [map_smul, LinearIsometryEquiv.symm_apply_apply, smul_smul,
      inv_mul_cancel₀ hc0, one_smul] at h2
    exact h2.symm
  have hconj_eq : ∀ ψ : QuditSpace (ZMod 2) (Fin Q.logicalDim),
      conjUnitary G (stdQuditPauliUnitary (B.xComb u) (B.zComb w))
        (B.encode ψ : QuditSpace (ZMod 2) ι) =
      (B.encode (conjUnitary Ubar (stdQuditPauliUnitary u w) ψ) : QuditSpace (ZMod 2) ι) := by
    intro ψ
    simp only [conjUnitary_apply, hG_symm, map_smul, stdQuditPauliUnitary_apply]
    rw [← B.encode_stdQuditPauli u w (Ubar.symm ψ), hG, smul_smul, inv_mul_cancel₀ hc0, one_smul]
  let μ₀ : ℂ := AddChar.FiniteField.primitiveChar_to_Complex (ZMod 2) (b' ⬝ᵥ B.xComb u') *
      (ν⁻¹ * μ * AddChar.FiniteField.primitiveChar_to_Complex (ZMod 2)
        (B.zComb w' ⬝ᵥ B.xComb u'))
  have hscalar : ∀ φ ∈ cssCodespace Q,
      stdQuditPauli (a' + B.xComb u') (b' + B.zComb w') φ = μ₀ • φ := by
    intro φ hφ
    let ψ : QuditSpace (ZMod 2) (Fin Q.logicalDim) := B.encode.symm ⟨φ, hφ⟩
    have hφ_eq : φ = (B.encode ψ : QuditSpace (ZMod 2) ι) := by
      simp [ψ]
    rw [hφ_eq]
    have h1 := hconj_eq ψ
    rw [hphys, hlog, smulUnitary_apply, smulUnitary_apply, map_smul, Submodule.coe_smul_of_tower,
      stdQuditPauliUnitary_apply, stdQuditPauliUnitary_apply, B.encode_stdQuditPauli] at h1
    have h2 : stdQuditPauli a' b' (B.encode ψ : QuditSpace (ZMod 2) ι) =
        (ν⁻¹ * μ) • stdQuditPauli (B.xComb u') (B.zComb w')
          (B.encode ψ : QuditSpace (ZMod 2) ι) := by
      have := congrArg (ν⁻¹ • ·) h1
      simpa [smul_smul, inv_mul_cancel₀ hν0, mul_assoc] using this
    have hinv_act : stdQuditPauli (B.xComb u') (B.zComb w')
        (stdQuditPauli (B.xComb u') (B.zComb w') (B.encode ψ : QuditSpace (ZMod 2) ι)) =
        AddChar.FiniteField.primitiveChar_to_Complex (ZMod 2) (B.zComb w' ⬝ᵥ B.xComb u') •
          (B.encode ψ : QuditSpace (ZMod 2) ι) := by
      have hc2 := congrArg (fun (U : UnitaryOp (ZMod 2) ι) ↦
          U (B.encode ψ : QuditSpace (ZMod 2) ι))
        (stdQuditPauliUnitary_comp_zmod2 (B.xComb u') (B.zComb w') (B.xComb u') (B.zComb w'))
      simp only [compUnitary_apply, smulUnitary_apply, stdQuditPauliUnitary_apply] at hc2
      have ha2 : B.xComb u' + B.xComb u' = 0 := by ext i; exact CharTwo.add_self_eq_zero _
      have hb2 : B.zComb w' + B.zComb w' = 0 := by ext i; exact CharTwo.add_self_eq_zero _
      rw [ha2, hb2] at hc2
      simpa using hc2
    have hmul_app := congrArg (stdQuditPauli (B.xComb u') (B.zComb w')) h2
    rw [map_smul, hinv_act, smul_smul] at hmul_app
    have hswap : stdQuditPauli (B.xComb u') (B.zComb w')
        (stdQuditPauli a' b' (B.encode ψ : QuditSpace (ZMod 2) ι)) =
        AddChar.FiniteField.primitiveChar_to_Complex (ZMod 2) (b' ⬝ᵥ B.xComb u') •
          stdQuditPauli (a' + B.xComb u') (b' + B.zComb w')
            (B.encode ψ : QuditSpace (ZMod 2) ι) := by
      have hc3 := congrArg (fun (U : UnitaryOp (ZMod 2) ι) ↦
          U (B.encode ψ : QuditSpace (ZMod 2) ι))
        (stdQuditPauliUnitary_comp_zmod2 (B.xComb u') (B.zComb w') a' b')
      simp only [compUnitary_apply, smulUnitary_apply, stdQuditPauliUnitary_apply] at hc3
      rw [add_comm (B.xComb u') a', add_comm (B.zComb w') b'] at hc3
      exact hc3
    rw [hswap] at hmul_app
    have hchar_sq := congrArg
      (AddChar.FiniteField.primitiveChar_to_Complex (ZMod 2) (b' ⬝ᵥ B.xComb u') • ·) hmul_app
    rw [smul_smul, ← AddChar.map_add_eq_mul, CharTwo.add_self_eq_zero,
      AddChar.map_zero_eq_one, one_smul, smul_smul] at hchar_sq
    exact hchar_sq
  have hiff := (stdQuditPauli_acts_as_scalar_on_codespace_iff Q _ _ μ₀).mp hscalar
  exact ⟨hiff.1, hiff.2.1⟩

/-- Extend a `Fin p → ZMod 2` vector along an embedding `t : Fin p ↪ Fin k` by zero off `im t`. -/
noncomputable def liftEmb {p k : ℕ} (t : Fin p ↪ Fin k) (a : Fin p → ZMod 2) :
    Fin k → ZMod 2 :=
  fun j ↦ if hj : ∃ x : Fin p, t x = j then a hj.choose else 0

theorem liftEmb_apply_emb {p k : ℕ} (t : Fin p ↪ Fin k) (a : Fin p → ZMod 2) (x : Fin p) :
    liftEmb t a (t x) = a x := by
  have hex : ∃ y : Fin p, t y = t x := ⟨x, rfl⟩
  simp only [liftEmb, hex, ↓reduceDIte]
  exact congrArg a (t.injective hex.choose_spec)

theorem liftEmb_apply_not_mem {p k : ℕ} (t : Fin p ↪ Fin k) (a : Fin p → ZMod 2)
    {j : Fin k} (hj : j ∉ Finset.univ.image t) : liftEmb t a j = 0 := by
  have hnot : ¬ ∃ x : Fin p, t x = j := by
    rintro ⟨x, rfl⟩; exact hj (Finset.mem_image_of_mem t (Finset.mem_univ x))
  simp [liftEmb, hnot]

theorem placeUnitary_smul {p k : ℕ} (t : Fin p ↪ Fin k) (c : ℂ) (hc : ‖c‖ = 1)
    (U : UnitaryOp (ZMod 2) (Fin p)) :
    placeUnitary t (smulUnitary c hc U) = smulUnitary c hc (placeUnitary t U) := by
  ext ψ y
  rw [placeUnitary_apply_sum, smulUnitary_apply, PiLp.smul_apply, smul_eq_mul,
    placeUnitary_apply_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [smulUnitary_apply, PiLp.smul_apply, smul_eq_mul, mul_assoc]

private lemma placeUnitary_symm_eq {p k : ℕ} (t : Fin p ↪ Fin k) (U : UnitaryOp (ZMod 2) (Fin p)) :
    (placeUnitary t U).symm = placeUnitary t U.symm := by
  apply LinearIsometryEquiv.ext; intro ψ
  apply (placeUnitary t U).injective
  rw [LinearIsometryEquiv.apply_symm_apply, ← compUnitary_apply, ← placeUnitary_comp,
    compUnitary_symm_right, placeUnitary_refl]
  rfl

theorem placeUnitary_conj {p k : ℕ} (t : Fin p ↪ Fin k) (U V : UnitaryOp (ZMod 2) (Fin p)) :
    conjUnitary (placeUnitary t U) (placeUnitary t V) = placeUnitary t (conjUnitary U V) := by
  rw [conjUnitary_eq_comp, conjUnitary_eq_comp, placeUnitary_symm_eq, placeUnitary_comp,
    placeUnitary_comp]

theorem placeUnitary_stdQuditPauli {p k : ℕ} (t : Fin p ↪ Fin k) (a b : Fin p → ZMod 2) :
    placeUnitary t (stdQuditPauliUnitary a b) =
      stdQuditPauliUnitary (liftEmb t a) (liftEmb t b) := by
  ext ψ y
  rw [placeUnitary_apply_sum, stdQuditPauliUnitary_apply, stdQuditPauli_apply]
  rw [Finset.sum_eq_single (y ∘ t - a)]
  · simp only [stdQuditPauliUnitary_apply, stdQuditPauli_apply, single_ofLp_apply, ↓reduceIte,
      mul_one]
    have hdot : b ⬝ᵥ (y ∘ t) = liftEmb t b ⬝ᵥ y := by
      simp only [dotProduct]
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image t))]
      · rw [Finset.sum_image (fun x₁ _ x₂ _ h ↦ t.injective h)]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [liftEmb_apply_emb]; rfl
      · intro j _ hj; rw [liftEmb_apply_not_mem t b hj, zero_mul]
    have harg : mergeTuple t (y ∘ t - a) y = y - liftEmb t a := by
      ext j
      by_cases hj : j ∈ Finset.univ.image t
      · obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hj
        rw [mergeTuple_apply_emb, Pi.sub_apply, Pi.sub_apply, liftEmb_apply_emb]; rfl
      · rw [mergeTuple_apply_not_mem t _ y hj, Pi.sub_apply, liftEmb_apply_not_mem t a hj,
          sub_zero]
    rw [hdot, harg]
  · intro x _ hx
    simp only [stdQuditPauliUnitary_apply, stdQuditPauli_apply, single_ofLp_apply]
    have hne : y ∘ t - a ≠ x := hx.symm
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem placeUnitary_comm_pauli_disjoint {p k : ℕ} (t : Fin p ↪ Fin k)
    (U : UnitaryOp (ZMod 2) (Fin p)) {u w : Fin k → ZMod 2}
    (hu : ∀ x : Fin p, u (t x) = 0) (hw : ∀ x : Fin p, w (t x) = 0) :
    conjUnitary (placeUnitary t U) (stdQuditPauliUnitary u w) = stdQuditPauliUnitary u w := by
  have hcomm : compUnitary (placeUnitary t U) (stdQuditPauliUnitary u w) =
      compUnitary (stdQuditPauliUnitary u w) (placeUnitary t U) := by
    ext ψ y
    simp only [compUnitary_apply, placeUnitary_apply_sum, stdQuditPauliUnitary_apply,
      stdQuditPauli_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hcomp : (y - u) ∘ t = y ∘ t := by ext x; simp [hu x]
    have hmerge : mergeTuple t a y - u = mergeTuple t a (y - u) := by
      ext j
      by_cases hj : j ∈ Finset.univ.image t
      · obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hj
        rw [Pi.sub_apply, mergeTuple_apply_emb, mergeTuple_apply_emb, hu x, sub_zero]
      · rw [Pi.sub_apply, mergeTuple_apply_not_mem t _ _ hj, mergeTuple_apply_not_mem t _ _ hj,
          Pi.sub_apply]
    have hdot : w ⬝ᵥ mergeTuple t a y = w ⬝ᵥ y := by
      simp only [dotProduct]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : j ∈ Finset.univ.image t
      · obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hj; simp [hw x]
      · rw [mergeTuple_apply_not_mem t _ _ hj]
    rw [hcomp, hmerge, hdot]; ring
  rw [conjUnitary_eq_comp, ← compUnitary_assoc, hcomm, compUnitary_assoc, compUnitary_symm_right,
    compUnitary_refl_right]

private lemma placeDisjointTuples_comm_pauli {p k : ℕ} {I : Finset (Fin p ↪ Fin k)}
    (hdisj : PairwiseDisjointTuples I) (U : UnitaryOp (ZMod 2) (Fin p))
    {u w : Fin k → ZMod 2}
    (hu : ∀ j ∈ coveredQudits I, u j = 0) (hw : ∀ j ∈ coveredQudits I, w j = 0) :
    conjUnitary (placeDisjointTuples I U) (stdQuditPauliUnitary u w) =
      stdQuditPauliUnitary u w := by
  rw [placeDisjointTuples_eq_prodUnitary hdisj U I.nodup_toList (by simp)]
  have hlist : ∀ L : List (Fin p ↪ Fin k), (∀ t ∈ L, t ∈ I) →
      conjUnitary (prodUnitary (L.map fun t ↦ placeUnitary t U)) (stdQuditPauliUnitary u w) =
        stdQuditPauliUnitary u w := by
    intro L hL
    induction L with
    | nil => simp
    | cons t ts ih =>
      simp only [List.map_cons, prodUnitary_cons, conjUnitary_comp]
      rw [ih (fun s hs ↦ hL s (List.mem_cons_of_mem t hs))]
      have htI : t ∈ I := hL t List.mem_cons_self
      exact placeUnitary_comm_pauli_disjoint t U
        (fun x ↦ hu (t x)
          (Finset.mem_biUnion.mpr ⟨t, htI, Finset.mem_image_of_mem t (Finset.mem_univ x)⟩))
        (fun x ↦ hw (t x)
          (Finset.mem_biUnion.mpr ⟨t, htI, Finset.mem_image_of_mem t (Finset.mem_univ x)⟩))
  exact hlist I.toList (fun t ht ↦ Finset.mem_toList.mp ht)

private lemma placeDisjointTuples_conj_on_tuple {p k : ℕ} {I : Finset (Fin p ↪ Fin k)}
    (hdisj : PairwiseDisjointTuples I) (U : UnitaryOp (ZMod 2) (Fin p))
    {t : Fin p ↪ Fin k} (ht : t ∈ I) (a b : Fin p → ZMod 2) :
    conjUnitary (placeDisjointTuples I U) (stdQuditPauliUnitary (liftEmb t a) (liftEmb t b)) =
      placeUnitary t (conjUnitary U (stdQuditPauliUnitary a b)) := by
  let I' : Finset (Fin p ↪ Fin k) := I.erase t
  have hnodup : (t :: I'.toList).Nodup := by
    rw [List.nodup_cons]; exact ⟨by simp [I'], I'.nodup_toList⟩
  have hmem : ∀ s, s ∈ t :: I'.toList ↔ s ∈ I := by
    intro s; simp only [List.mem_cons, Finset.mem_toList, I', Finset.mem_erase]
    constructor
    · rintro (rfl | ⟨_, hs⟩)
      · exact ht
      · exact hs
    · intro hs; by_cases hst : s = t
      · exact Or.inl hst
      · exact Or.inr ⟨hst, hs⟩
  rw [placeDisjointTuples_eq_prodUnitary hdisj U hnodup hmem, List.map_cons, prodUnitary_cons,
    conjUnitary_comp]
  have hdisj' : PairwiseDisjointTuples I' :=
    fun s₁ hs₁ s₂ hs₂ hne ↦ hdisj s₁ (Finset.mem_of_mem_erase hs₁) s₂
      (Finset.mem_of_mem_erase hs₂) hne
  have hrest_eq : prodUnitary (I'.toList.map fun s ↦ placeUnitary s U) =
      placeDisjointTuples I' U :=
    (placeDisjointTuples_eq_prodUnitary hdisj' U I'.nodup_toList (by simp)).symm
  rw [hrest_eq]
  have hnot_cov : ∀ j ∈ coveredQudits I', j ∉ Finset.univ.image t := by
    intro j hj hjt
    obtain ⟨s, hs, hjs⟩ := Finset.mem_biUnion.mp hj
    have hsne : s ≠ t := (Finset.mem_erase.mp hs).1
    exact Finset.disjoint_left.mp (hdisj s (Finset.mem_of_mem_erase hs) t ht hsne) hjs hjt
  rw [placeDisjointTuples_comm_pauli hdisj' U
    (fun j hj ↦ liftEmb_apply_not_mem t a (hnot_cov j hj))
    (fun j hj ↦ liftEmb_apply_not_mem t b (hnot_cov j hj)),
    ← placeUnitary_stdQuditPauli, placeUnitary_conj]

private lemma gateCNOT_symm_eq : gateCNOT.symm = gateCNOT := by
  apply LinearIsometryEquiv.ext; intro ψ
  apply gateCNOT.injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  ext x
  simp only [gateCNOT_apply]
  exact congrArg ψ.ofLp (by ext i; fin_cases i <;> simp [add_assoc, CharTwo.add_self_eq_zero])

private lemma conj_gateCNOT_X0 :
    conjUnitary gateCNOT (stdQuditPauliUnitary (Pi.single 0 1) 0) =
      stdQuditPauliUnitary (Pi.single 0 1 + Pi.single 1 1) 0 := by
  ext ψ x
  simp only [conjUnitary_apply, gateCNOT_symm_eq, gateCNOT_apply, stdQuditPauliUnitary_apply,
    stdQuditPauli_apply, zero_dotProduct, AddChar.map_zero_eq_one, one_mul]
  exact congrArg ψ.ofLp (by
    ext i
    have hsub : ∀ u v : ZMod 2, u - v = u + v := fun u v ↦ by rw [sub_eq_add_neg, CharTwo.neg_eq]
    let e0 : Fin 2 → ZMod 2 := Pi.single 0 1
    let e1 : Fin 2 → ZMod 2 := Pi.single 1 1
    fin_cases i
    · change x 0 - e0 0 = x 0 - (e0 0 + e1 0)
      simp [e0, e1]
    · change (x 1 + x 0 - e0 1) + (x 0 - e0 0) = x 1 - (e0 1 + e1 1)
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [e0, e1, Pi.single_apply, h10, ↓reduceIte, hsub, add_zero, zero_add]
      have h2 := CharTwo.add_self_eq_zero (x 0)
      calc x 1 + x 0 + (x 0 + 1) = x 1 + (x 0 + x 0) + 1 := by ring
        _ = x 1 + 1 := by rw [h2, add_zero])

private lemma conj_gateCNOT_X1 :
    conjUnitary gateCNOT (stdQuditPauliUnitary (Pi.single 1 1) 0) =
      stdQuditPauliUnitary (Pi.single 1 1) 0 := by
  ext ψ x
  simp only [conjUnitary_apply, gateCNOT_symm_eq, gateCNOT_apply, stdQuditPauliUnitary_apply,
    stdQuditPauli_apply, zero_dotProduct, AddChar.map_zero_eq_one, one_mul]
  exact congrArg ψ.ofLp (by
    ext i
    have hsub : ∀ u v : ZMod 2, u - v = u + v := fun u v ↦ by rw [sub_eq_add_neg, CharTwo.neg_eq]
    let e1 : Fin 2 → ZMod 2 := Pi.single 1 1
    fin_cases i
    · change x 0 - e1 0 = x 0 - e1 0
      rfl
    · change (x 1 + x 0 - e1 1) + (x 0 - e1 0) = x 1 - e1 1
      have h01 : (0 : Fin 2) ≠ 1 := by decide
      simp only [e1, Pi.single_apply, h01, ↓reduceIte, hsub, add_zero]
      have h2 := CharTwo.add_self_eq_zero (x 0)
      calc x 1 + x 0 + 1 + x 0 = x 1 + (x 0 + x 0) + 1 := by ring
        _ = x 1 + 1 := by rw [h2, add_zero])

end LogicalPauliBridge

/-! ### 3. Section 4.2 Impossibility (`prop:no-partial-from-H-type`, `prop:no-h-cnot`) -/

section Section42Impossibility

variable {mX mZ ι : Type*} [Fintype mX] [Fintype mZ] [Fintype ι] [DecidableEq ι]

/-- Conjugating a pure `X`-Pauli by a factored 1-local Clifford circuit. -/
theorem oneLocalClifford_conj_x (v : SmallCliffordCircuit ι) (c : ℂ) (hc : ‖c‖ = 1)
    (a₀ b₀ a : ι → ZMod 2) :
    ∃ (ν : ℂ) (hν : ‖ν‖ = 1),
      conjUnitary (smulUnitary c hc (compUnitary v.toUnitary (stdQuditPauliUnitary a₀ b₀)))
        (stdQuditPauliUnitary a 0) =
      smulUnitary ν hν (stdQuditPauliUnitary
        (restrictVec (gateSupport v {.I, .P, .HP, .PHP}) a)
        (restrictVec (gateSupport v {.P, .HP, .PH, .H}) a)) := by
  obtain ⟨c₁, hc₁, h1⟩ := conjUnitary_smallClifford_x v a
  rw [conjUnitary_smulUnitary_left, conjUnitary_comp, stdQuditPauliUnitary_conj_zmod2,
    conjUnitary_smulUnitary_right, h1, smulUnitary_smulUnitary]
  exact ⟨_, _, rfl⟩

/-- Conjugating a pure `Z`-Pauli by a factored 1-local Clifford circuit. -/
theorem oneLocalClifford_conj_z (v : SmallCliffordCircuit ι) (c : ℂ) (hc : ‖c‖ = 1)
    (a₀ b₀ b : ι → ZMod 2) :
    ∃ (ν : ℂ) (hν : ‖ν‖ = 1),
      conjUnitary (smulUnitary c hc (compUnitary v.toUnitary (stdQuditPauliUnitary a₀ b₀)))
        (stdQuditPauliUnitary 0 b) =
      smulUnitary ν hν (stdQuditPauliUnitary
        (restrictVec (gateSupport v {.HP, .PHP, .PH, .H}) b)
        (restrictVec (gateSupport v {.I, .P, .PHP, .PH}) b)) := by
  obtain ⟨c₁, hc₁, h1⟩ := conjUnitary_smallClifford_z v b
  rw [conjUnitary_smulUnitary_left, conjUnitary_comp, stdQuditPauliUnitary_conj_zmod2,
    conjUnitary_smulUnitary_right, h1, smulUnitary_smulUnitary]
  exact ⟨_, _, rfl⟩

/-- **Proposition `prop:no-partial-from-H-type`** (`main.tex:563-572`): if `Q` is a non-splitting
CSS code and a 1-local Clifford circuit `G` implements a partially addressable logical unitary on
`B` (leaving at least one logical qubit `j₀` untouched), then its compiled `C_{P,H}` circuit `v`
contains no `H`, `PH`, or `HP` gates (`v_H = v_PH = v_HP = ∅`). -/
theorem no_partial_addressable_H_type {Q : CSSCode (ZMod 2) mX mZ ι}
    (hns : IsNonSplittingCSS Q) (B : CSSLogicalBasis Q)
    {p : ℕ} (U : UnitaryOp (ZMod 2) (Fin p))
    {I : Finset (Fin p ↪ Fin Q.logicalDim)} (hdisj : PairwiseDisjointTuples I)
    {j₀ : Fin Q.logicalDim} (hj₀ : j₀ ∉ coveredQudits I)
    {G : UnitaryOp (ZMod 2) ι} (hG_mem : G ∈ oneLocalCliffordSet ι)
    (hG_act : HasLogicalActionUpToPhase B G (placeDisjointTuples I U)) :
    ∃ (v : SmallCliffordCircuit ι) (c : ℂ) (hc : ‖c‖ = 1) (a₀ b₀ : ι → ZMod 2),
      G = smulUnitary c hc (compUnitary v.toUnitary (stdQuditPauliUnitary a₀ b₀)) ∧
      gateSupport v {.H} = ∅ ∧ gateSupport v {.PH} = ∅ ∧ gateSupport v {.HP} = ∅ := by
  obtain ⟨v, c, hc, a₀, b₀, rfl, hH, hPH, hHP⟩ := clifford_splits_on_H_types Q hG_mem hG_act.1
  have hX_comm : conjUnitary (placeDisjointTuples I U)
      (stdQuditPauliUnitary (Pi.single j₀ 1) 0) =
      smulUnitary 1 norm_one (stdQuditPauliUnitary (Pi.single j₀ 1) 0) := by
    rw [smulUnitary_one]
    exact placeDisjointTuples_comm_pauli hdisj U
      (fun j hj ↦ by simp [show j ≠ j₀ from fun h ↦ hj₀ (h ▸ hj)]) (fun _ _ ↦ rfl)
  have hZ_comm : conjUnitary (placeDisjointTuples I U)
      (stdQuditPauliUnitary 0 (Pi.single j₀ 1)) =
      smulUnitary 1 norm_one (stdQuditPauliUnitary 0 (Pi.single j₀ 1)) := by
    rw [smulUnitary_one]
    exact placeDisjointTuples_comm_pauli hdisj U (fun _ _ ↦ rfl)
      (fun j hj ↦ by simp [show j ≠ j₀ from fun h ↦ hj₀ (h ▸ hj)])
  have hno_X_univ : gateSupport v {.I, .P, .HP, .PHP} ≠ ∅ := by
    intro hemp
    obtain ⟨ν, hν, hphys⟩ := oneLocalClifford_conj_x v c hc a₀ b₀ (B.xComb (Pi.single j₀ 1))
    rw [hemp, restrictVec_empty] at hphys
    have hst := (clifford_logicalAction_pauli_equiv B hG_act hX_comm
      (by simpa [B.zComb_zero] using hphys)).1
    rw [zero_add, B.xComb_mem_xStabilizer_iff] at hst
    exact absurd (congrFun hst j₀) (by simp)
  have hno_Z_univ : gateSupport v {.I, .P, .PHP, .PH} ≠ ∅ := by
    intro hemp
    obtain ⟨ν, hν, hphys⟩ := oneLocalClifford_conj_z v c hc a₀ b₀ (B.zComb (Pi.single j₀ 1))
    rw [hemp, restrictVec_empty] at hphys
    have hst := (clifford_logicalAction_pauli_equiv B hG_act hZ_comm
      (by simpa [B.xComb_zero] using hphys)).2
    rw [zero_add, B.zComb_mem_zStabilizer_iff] at hst
    exact absurd (congrFun hst j₀) (by simp)
  have hVH : gateSupport v {.H} = ∅ := by
    rcases (isNonSplittingCSS_iff Q).mp hns _ hH with h | h
    · exact h
    · exfalso; apply hno_X_univ
      ext i; simp only [mem_gateSupport_iff,
        Finset.notMem_empty, iff_false]
      have hi : v i = .H := by simpa [mem_gateSupport_iff] using Finset.eq_univ_iff_forall.mp h i
      simp [hi]
  have hVPH : gateSupport v {.PH} = ∅ := by
    rcases (isNonSplittingCSS_iff Q).mp hns _ hPH with h | h
    · exact h
    · exfalso; apply hno_X_univ
      ext i; simp only [mem_gateSupport_iff,
        Finset.notMem_empty, iff_false]
      have hi : v i = .PH := by simpa [mem_gateSupport_iff] using Finset.eq_univ_iff_forall.mp h i
      simp [hi]
  have hVHP : gateSupport v {.HP} = ∅ := by
    rcases (isNonSplittingCSS_iff Q).mp hns _ hHP with h | h
    · exact h
    · exfalso; apply hno_Z_univ
      ext i; simp only [mem_gateSupport_iff,
        Finset.notMem_empty, iff_false]
      have hi : v i = .HP := by simpa [mem_gateSupport_iff] using Finset.eq_univ_iff_forall.mp h i
      simp [hi]
  exact ⟨v, c, hc, a₀, b₀, rfl, hVH, hVPH, hVHP⟩

theorem liftEmb_fin1_one {k : ℕ} (t : Fin 1 ↪ Fin k) :
    liftEmb t (fun _ : Fin 1 ↦ (1 : ZMod 2)) = Pi.single (t 0) 1 := by
  ext j; by_cases hj : j = t 0
  · subst hj; simp [liftEmb_apply_emb]
  · have hnot : j ∉ Finset.univ.image t := by
      intro hm; obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hm
      exact hj (by rw [Subsingleton.elim x 0])
    simp [liftEmb_apply_not_mem t _ hnot, hj]

theorem liftEmb_zero {p k : ℕ} (t : Fin p ↪ Fin k) :
    liftEmb t (0 : Fin p → ZMod 2) = 0 := by
  ext j; by_cases hj : j ∈ Finset.univ.image t
  · obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hj; simp [liftEmb_apply_emb]
  · simp [liftEmb_apply_not_mem t _ hj]

/-- **Proposition `prop:no-h-cnot` (single-qubit gates `H, PH, HP`)** (`main.tex:576-594`):
none of `H`, `PH`, or `HP` is 1-local Clifford partially addressable on any non-splitting CSS
code. -/
theorem not_partialAddressable_H_PH_HP {Q : CSSCode (ZMod 2) mX mZ ι}
    (hns : IsNonSplittingCSS Q) (B : CSSLogicalBasis Q) :
    ¬ IsPartialAddressable B (oneLocalCliffordSet ι) gateH1 ∧
    ¬ IsPartialAddressable B (oneLocalCliffordSet ι) gatePH1 ∧
    ¬ IsPartialAddressable B (oneLocalCliffordSet ι) gateHP1 := by
  have hauxX : ∀ (U : UnitaryOp (ZMod 2) (Fin 1)),
      (∃ (μ : ℂ) (hμ : ‖μ‖ = 1), conjUnitary U gateX1 = smulUnitary μ hμ gateZ1) →
      ¬ IsPartialAddressable B (oneLocalCliffordSet ι) U := by
    rintro U ⟨μ, hμ, hUX⟩ ⟨I, hne, hdisj, ⟨j₀, hj₀⟩, G, hG_mem, hG_log, hG_phase⟩
    have hG_act : HasLogicalActionUpToPhase B G (placeDisjointTuples I U) := ⟨hG_log, hG_phase⟩
    obtain ⟨v, c, hc, a₀, b₀, rfl, hVH, hVPH, _⟩ :=
      no_partial_addressable_H_type hns B U hdisj hj₀ hG_mem hG_act
    have hX_univ : gateSupport v {.I, .P, .HP, .PHP} = Finset.univ := by
      ext i; simp only [mem_gateSupport_iff, Finset.mem_univ, iff_true]
      cases hvi : v i
      · simp
      · simp
      · simp
      · simp
      · exfalso; have : i ∈ gateSupport v {.PH} := by simp [mem_gateSupport_iff, hvi]
        simp [hVPH] at this
      · exfalso; have : i ∈ gateSupport v {.H} := by simp [mem_gateSupport_iff, hvi]
        simp [hVH] at this
    obtain ⟨t, ht⟩ := hne
    have h0 : (fun _ : Fin 1 ↦ (0 : ZMod 2)) = 0 := rfl
    have hlog_conj : conjUnitary (placeDisjointTuples I U)
        (stdQuditPauliUnitary (Pi.single (t 0) 1) 0) =
        smulUnitary μ hμ (stdQuditPauliUnitary 0 (Pi.single (t 0) 1)) := by
      rw [← liftEmb_fin1_one t, ← liftEmb_zero t, placeDisjointTuples_conj_on_tuple hdisj U ht,
        ← h0, ← gateX1_eq, hUX, placeUnitary_smul, gateZ1_eq, placeUnitary_stdQuditPauli,
        h0, liftEmb_fin1_one t, liftEmb_zero t]
    obtain ⟨ν, hν, hphys⟩ := oneLocalClifford_conj_x v c hc a₀ b₀ (B.xComb (Pi.single (t 0) 1))
    rw [hX_univ, restrictVec_univ] at hphys
    have hst := (clifford_logicalAction_pauli_equiv B hG_act hlog_conj
      (by simpa [B.zComb_zero] using hphys)).1
    rw [B.xComb_zero, add_zero, B.xComb_mem_xStabilizer_iff] at hst
    exact absurd (congrFun hst (t 0)) (by simp)
  have hHP_not : ¬ IsPartialAddressable B (oneLocalCliffordSet ι) gateHP1 := by
    rintro ⟨I, hne, hdisj, ⟨j₀, hj₀⟩, G, hG_mem, hG_log, hG_phase⟩
    have hG_act : HasLogicalActionUpToPhase B G (placeDisjointTuples I gateHP1) :=
      ⟨hG_log, hG_phase⟩
    obtain ⟨v, c, hc, a₀, b₀, rfl, hVH, _, hVHP⟩ :=
      no_partial_addressable_H_type hns B gateHP1 hdisj hj₀ hG_mem hG_act
    have hZ_univ : gateSupport v {.I, .P, .PHP, .PH} = Finset.univ := by
      ext i; simp only [mem_gateSupport_iff, Finset.mem_univ, iff_true]
      cases hvi : v i
      · simp
      · simp
      · exfalso; have : i ∈ gateSupport v {.HP} := by simp [mem_gateSupport_iff, hvi]
        simp [hVHP] at this
      · simp
      · simp
      · exfalso; have : i ∈ gateSupport v {.H} := by simp [mem_gateSupport_iff, hvi]
        simp [hVH] at this
    obtain ⟨t, ht⟩ := hne
    obtain ⟨μ, hμ, hUZ⟩ := SmallClifford.HP.conj_Z
    rw [SmallClifford.toUnitary_HP] at hUZ
    have h0 : (fun _ : Fin 1 ↦ (0 : ZMod 2)) = 0 := rfl
    have hlog_conj : conjUnitary (placeDisjointTuples I gateHP1)
        (stdQuditPauliUnitary 0 (Pi.single (t 0) 1)) =
        smulUnitary μ hμ (stdQuditPauliUnitary (Pi.single (t 0) 1) 0) := by
      rw [← liftEmb_fin1_one t, ← liftEmb_zero t,
        placeDisjointTuples_conj_on_tuple hdisj gateHP1 ht, ← h0, ← gateZ1_eq, hUZ,
        placeUnitary_smul, placeUnitary_stdQuditPauli]
      simp only [SmallClifford.zAction_HP, h0, liftEmb_fin1_one t, liftEmb_zero t]
    obtain ⟨ν, hν, hphys⟩ := oneLocalClifford_conj_z v c hc a₀ b₀ (B.zComb (Pi.single (t 0) 1))
    rw [hZ_univ, restrictVec_univ] at hphys
    have hst := (clifford_logicalAction_pauli_equiv B hG_act hlog_conj
      (by simpa [B.xComb_zero] using hphys)).2
    rw [B.zComb_zero, add_zero, B.zComb_mem_zStabilizer_iff] at hst
    exact absurd (congrFun hst (t 0)) (by simp)
  refine ⟨hauxX gateH1 ⟨1, norm_one, by simpa using conj_gateH1_X⟩, hauxX gatePH1 ?_, hHP_not⟩
  obtain ⟨μ, hμ, hX⟩ := SmallClifford.PH.conj_X
  rw [SmallClifford.toUnitary_PH] at hX
  exact ⟨μ, hμ, by simpa [gateZ1_eq] using hX⟩

/-- No 1-local Clifford circuit on any binary CSS code can implement a disjoint family of logical
`CNOT` gates containing a tuple `t ∈ I` (up to global phase). -/
theorem no_oneLocalClifford_CNOT_on_tuple {Q : CSSCode (ZMod 2) mX mZ ι}
    (B : CSSLogicalBasis Q) {I : Finset (Fin 2 ↪ Fin Q.logicalDim)}
    (hdisj : PairwiseDisjointTuples I) {t : Fin 2 ↪ Fin Q.logicalDim} (ht : t ∈ I)
    {G : UnitaryOp (ZMod 2) ι} (hG_mem : G ∈ oneLocalCliffordSet ι)
    (hG_act : HasLogicalActionUpToPhase B G (placeDisjointTuples I gateCNOT)) : False := by
  obtain ⟨v, c, hc, a₀, b₀, rfl, hVH, hVPH, _⟩ := clifford_splits_on_H_types Q hG_mem hG_act.1
  let S : Finset ι := gateSupport v {.I, .P, .HP, .PHP}
  have hS_compl : Sᶜ = gateSupport v {.PH} ∪ gateSupport v {.H} := by
    ext i; cases hvi : v i <;> simp [S, mem_gateSupport_iff, hvi]
  have hS_split : CSSCodeSplitsOn Q S := by
    have hU := cssCodeSplitsOn_union hVPH hVH
    rw [← hS_compl] at hU; simpa using hU.compl
  have hlift0 : liftEmb t (Pi.single 0 (1 : ZMod 2)) = Pi.single (t 0) 1 := by
    ext j; by_cases hj : j ∈ Finset.univ.image t
    · obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hj
      rw [liftEmb_apply_emb]; fin_cases x <;> simp [t.injective.eq_iff]
    · have hne0 : j ≠ t 0 := fun h ↦ hj (h ▸ Finset.mem_image_of_mem t (Finset.mem_univ 0))
      simp [liftEmb_apply_not_mem t _ hj, hne0]
  have hlift1 : liftEmb t (Pi.single 1 (1 : ZMod 2)) = Pi.single (t 1) 1 := by
    ext j; by_cases hj : j ∈ Finset.univ.image t
    · obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hj
      rw [liftEmb_apply_emb]; fin_cases x <;> simp [t.injective.eq_iff]
    · have hne1 : j ≠ t 1 := fun h ↦ hj (h ▸ Finset.mem_image_of_mem t (Finset.mem_univ 1))
      simp [liftEmb_apply_not_mem t _ hj, hne1]
  have hlift01 : liftEmb t (Pi.single 0 1 + Pi.single 1 (1 : ZMod 2)) =
      Pi.single (t 0) 1 + Pi.single (t 1) 1 := by
    ext j; by_cases hj : j ∈ Finset.univ.image t
    · obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hj
      rw [liftEmb_apply_emb]; fin_cases x <;> simp [t.injective.eq_iff]
    · have hne0 : j ≠ t 0 := fun h ↦ hj (h ▸ Finset.mem_image_of_mem t (Finset.mem_univ 0))
      have hne1 : j ≠ t 1 := fun h ↦ hj (h ▸ Finset.mem_image_of_mem t (Finset.mem_univ 1))
      simp [liftEmb_apply_not_mem t _ hj, hne0, hne1]
  have hlog0 : conjUnitary (placeDisjointTuples I gateCNOT)
      (stdQuditPauliUnitary (Pi.single (t 0) 1) 0) =
      smulUnitary 1 norm_one (stdQuditPauliUnitary (Pi.single (t 0) 1 + Pi.single (t 1) 1) 0) := by
    rw [smulUnitary_one]
    conv_lhs => rw [← hlift0, ← liftEmb_zero t]
    rw [placeDisjointTuples_conj_on_tuple hdisj gateCNOT ht, conj_gateCNOT_X0,
      placeUnitary_stdQuditPauli, hlift01, liftEmb_zero t]
  have hlog1 : conjUnitary (placeDisjointTuples I gateCNOT)
      (stdQuditPauliUnitary (Pi.single (t 1) 1) 0) =
      smulUnitary 1 norm_one (stdQuditPauliUnitary (Pi.single (t 1) 1) 0) := by
    rw [smulUnitary_one]
    conv_lhs => rw [← hlift1, ← liftEmb_zero t]
    rw [placeDisjointTuples_conj_on_tuple hdisj gateCNOT ht, conj_gateCNOT_X1,
      placeUnitary_stdQuditPauli, hlift1, liftEmb_zero t]
  obtain ⟨ν₀, hν₀, hphys0⟩ := oneLocalClifford_conj_x v c hc a₀ b₀ (B.xComb (Pi.single (t 0) 1))
  obtain ⟨ν₁, hν₁, hphys1⟩ := oneLocalClifford_conj_x v c hc a₀ b₀ (B.xComb (Pi.single (t 1) 1))
  have hst0 := (clifford_logicalAction_pauli_equiv B hG_act hlog0
    (by simpa [B.zComb_zero] using hphys0)).1
  have hst1 := (clifford_logicalAction_pauli_equiv B hG_act hlog1
    (by simpa [B.zComb_zero] using hphys1)).1
  have hS_x1 : restrictVec S (B.xComb (Pi.single (t 1) 1)) ∈ Q.xStabilizer := by
    have hres := hS_split.1 _ hst0
    have heq : restrictVec S (restrictVec S (B.xComb (Pi.single (t 0) 1)) +
        B.xComb (Pi.single (t 0) 1 + Pi.single (t 1) 1)) =
        restrictVec S (B.xComb (Pi.single (t 1) 1)) := by
      rw [B.xComb_add]; ext i
      by_cases hi : i ∈ S
      · simp only [restrictVec_apply, hi, ↓reduceIte, Pi.add_apply]
        have h2 := CharTwo.add_self_eq_zero (B.xComb (Pi.single (t 0) 1) i)
        calc _ = (B.xComb (Pi.single (t 0) 1) i + B.xComb (Pi.single (t 0) 1) i) +
              B.xComb (Pi.single (t 1) 1) i := by ring
          _ = B.xComb (Pi.single (t 1) 1) i := by rw [h2, zero_add]
      · simp [restrictVec_apply, hi]
    rwa [heq] at hres
  have hx1_stab : B.xComb (Pi.single (t 1) 1) ∈ Q.xStabilizer := by
    have hadd := Q.xStabilizer.add_mem hS_x1 hst1
    have heq : restrictVec S (B.xComb (Pi.single (t 1) 1)) +
        (restrictVec S (B.xComb (Pi.single (t 1) 1)) + B.xComb (Pi.single (t 1) 1)) =
        B.xComb (Pi.single (t 1) 1) := by
      ext i; simp only [Pi.add_apply]
      have h2 := CharTwo.add_self_eq_zero (restrictVec S (B.xComb (Pi.single (t 1) 1)) i)
      calc _ = (restrictVec S (B.xComb (Pi.single (t 1) 1)) i +
            restrictVec S (B.xComb (Pi.single (t 1) 1)) i) +
            B.xComb (Pi.single (t 1) 1) i := by ring
        _ = B.xComb (Pi.single (t 1) 1) i := by rw [h2, zero_add]
    rwa [heq] at hadd
  rw [B.xComb_mem_xStabilizer_iff] at hx1_stab
  exact absurd (congrFun hx1_stab (t 1)) (by simp)

/-- **Proposition `prop:no-h-cnot` (`CNOT`)** (`main.tex:576-594`): `CNOT` is not 1-local Clifford
partially addressable on any binary CSS code (and in particular on any non-splitting CSS code). -/
theorem not_partialAddressable_CNOT {Q : CSSCode (ZMod 2) mX mZ ι} (B : CSSLogicalBasis Q) :
    ¬ IsPartialAddressable B (oneLocalCliffordSet ι) gateCNOT := by
  rintro ⟨I, ⟨t, ht⟩, hdisj, _, G, hG_mem, hG_log, hG_phase⟩
  exact no_oneLocalClifford_CNOT_on_tuple B hdisj ht hG_mem ⟨hG_log, hG_phase⟩

/-! ### 4. Section 4.2 Rate Bound Corollary Counterexample (`main.tex:597-604`) -/

/-- The trivial `⟦2, 2, 1⟧` CSS code with empty stabilizer matrices (`S_X = S_Z = 0`). -/
def trivialTwoQubitCSS : CSSCode (ZMod 2) (Fin 0) (Fin 0) (Fin 2) where
  hX := 0
  hZ := 0
  comm := by ext i; exact Fin.elim0 i

/-- **Counterexample to the literal `1 / (2d + 1)` rate bound in Section 4.2 Corollary**
(`main.tex:597-604`): the trivial `⟦2, 2, 1⟧` CSS code has `n = 2`, `k = 2`, `d = 1`, rate
`codeRate = 1 > 1 / (2 · 1 + 1) = 1 / 3`, yet `H`, `PH`, and `HP` are all 1-local Clifford
addressable on it. -/
theorem counterexample_clifford_rate_bound_two_d_plus_one :
    trivialTwoQubitCSS.logicalDim = 2 ∧
    trivialTwoQubitCSS.minDistance = 1 ∧
    codeRate trivialTwoQubitCSS > 1 / (2 * (trivialTwoQubitCSS.minDistance : ℝ) + 1) ∧
    ∃ B : CSSLogicalBasis trivialTwoQubitCSS,
      IsAddressable B (oneLocalCliffordSet (Fin 2)) gateH1 ∧
      IsAddressable B (oneLocalCliffordSet (Fin 2)) gatePH1 ∧
      IsAddressable B (oneLocalCliffordSet (Fin 2)) gateHP1 := by
  have hXbot : trivialTwoQubitCSS.xStabilizer = ⊥ := by
    ext v; simp [CSSCode.mem_xStabilizer_iff, trivialTwoQubitCSS, eq_comm]
  have hZbot : trivialTwoQubitCSS.zStabilizer = ⊥ := by
    ext v; simp [CSSCode.mem_zStabilizer_iff, trivialTwoQubitCSS, eq_comm]
  have hXtop : trivialTwoQubitCSS.xCode = ⊤ := by
    ext v; simp [CSSCode.mem_xCode_iff, trivialTwoQubitCSS]
  have hZtop : trivialTwoQubitCSS.zCode = ⊤ := by
    ext v; simp [CSSCode.mem_zCode_iff, trivialTwoQubitCSS]
  have hk : trivialTwoQubitCSS.logicalDim = 2 := by
    rw [CSSCode.logicalDim_def, hZtop, hXbot, finrank_top, finrank_bot, Module.finrank_pi,
      Fintype.card_fin, Nat.sub_zero]
  have hd : trivialTwoQubitCSS.minDistance = 1 := by
    apply le_antisymm
    · let e0 : Fin 2 → ZMod 2 := Pi.single 0 1
      have hmem : e0 ∈ trivialTwoQubitCSS.nontrivialLogicalSet := by
        left
        refine ⟨by rw [hZtop]; trivial, ?_⟩
        rw [hXbot, SetLike.mem_coe, Submodule.mem_bot]
        intro h; exact absurd (congrFun h 0) (by simp [e0])
      have hle := trivialTwoQubitCSS.minDistance_le hmem
      have hwt : hammingNorm e0 = 1 := by decide
      omega
    · exact trivialTwoQubitCSS.minDistance_pos (by omega)
  have hrate : codeRate trivialTwoQubitCSS >
      1 / (2 * (trivialTwoQubitCSS.minDistance : ℝ) + 1) := by
    rw [codeRate_eq_div, hk, hd, Fintype.card_fin]
    norm_num
  let B : CSSLogicalBasis trivialTwoQubitCSS :=
    { xLog := fun i ↦ Pi.single (finCongr hk i) 1
      zLog := fun j ↦ Pi.single (finCongr hk j) 1
      xLog_mem := fun _ ↦ by rw [hZtop]; trivial
      zLog_mem := fun _ ↦ by rw [hXtop]; trivial
      dot_xLog_zLog := fun i j ↦ by
        simp only [dotProduct_single, mul_one, Pi.single_apply]
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij, Ne.symm hij] }
  have hcodespace : cssCodespace trivialTwoQubitCSS = ⊤ := by
    ext u
    simp only [Submodule.mem_top, iff_true, mem_cssCodespace_iff_stabilized, hXbot, hZbot,
      Submodule.mem_bot]
    exact ⟨fun a ha ↦ by subst ha; simp, fun b hb ↦ by subst hb; simp⟩
  have hB_encode : ∀ ψ : QuditSpace (ZMod 2) (Fin trivialTwoQubitCSS.logicalDim),
      ∀ y : Fin 2 → ZMod 2,
        (B.encode ψ : QuditSpace (ZMod 2) (Fin 2)).ofLp y = ψ.ofLp (y ∘ finCongr hk) := by
    have hbasis : ∀ v : Fin trivialTwoQubitCSS.logicalDim → ZMod 2, ∀ y : Fin 2 → ZMod 2,
        (B.encode (EuclideanSpace.single v (1 : ℂ)) : QuditSpace (ZMod 2) (Fin 2)).ofLp y =
          (EuclideanSpace.single v (1 : ℂ)).ofLp (y ∘ finCongr hk) := by
      intro v y
      rw [B.encode_single, single_ofLp_apply]
      have hcard1 : Nat.card trivialTwoQubitCSS.xStabilizer = 1 := by
        rw [hXbot]; exact Nat.card_unique
      have hxcomb : B.xComb v = fun j ↦ v ((finCongr hk).symm j) := by
        ext j
        simp only [CSSLogicalBasis.xComb_eq_sum, B, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Pi.single_apply]
        rw [Finset.sum_eq_single ((finCongr hk).symm j)]
        · simp
        · intro i _ hi
          have hne : j ≠ finCongr hk i := fun h ↦ hi (by simp [h])
          simp only [finCongr_apply, mul_ite, mul_one, mul_zero, ite_eq_right_iff] at hne ⊢
          intro heq; exact absurd heq hne
        · intro h; exact absurd (Finset.mem_univ _) h
      have hiff : y - B.xComb v ∈ trivialTwoQubitCSS.xStabilizer ↔ y ∘ finCongr hk = v := by
        rw [hXbot, Submodule.mem_bot, sub_eq_zero, hxcomb]
        constructor
        · intro h; ext i; have := congrFun h (finCongr hk i); simpa using this
        · intro h; ext j; have := congrFun h ((finCongr hk).symm j); simpa using this
      by_cases hy : y - B.xComb v ∈ trivialTwoQubitCSS.xStabilizer
      · rw [cssCosetVector_apply_of_mem hy, hcard1, hiff.mp hy]; simp
      · rw [cssCosetVector_apply_of_notMem hy]; simp [mt hiff.mpr hy]
    intro ψ y
    have hdecomp : ψ = ∑ v : Fin trivialTwoQubitCSS.logicalDim → ZMod 2,
        ψ.ofLp v • EuclideanSpace.single v (1 : ℂ) := by
      ext v
      have h := map_sum (EuclideanSpace.projₗ v :
          QuditSpace (ZMod 2) (Fin trivialTwoQubitCSS.logicalDim) →ₗ[ℂ] ℂ)
        (fun x ↦ ψ.ofLp x • EuclideanSpace.single x (1 : ℂ)) Finset.univ
      change ψ.ofLp v = (EuclideanSpace.projₗ v) _
      rw [h]; simp [EuclideanSpace.projₗ]
    conv_lhs => rw [hdecomp]
    simp only [map_sum, map_smul, Submodule.coe_sum, Submodule.coe_smul_of_tower]
    have hsum : ∀ (s : Finset (Fin trivialTwoQubitCSS.logicalDim → ZMod 2))
        (f : (Fin trivialTwoQubitCSS.logicalDim → ZMod 2) → QuditSpace (ZMod 2) (Fin 2)),
        (∑ v ∈ s, f v).ofLp y = ∑ v ∈ s, (f v).ofLp y := by
      intro s f; classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a t ha ih => simp [Finset.sum_insert ha, ih]
    rw [hsum]
    conv_lhs =>
      arg 2; ext v
      rw [PiLp.smul_apply, smul_eq_mul, hbasis v y, single_ofLp_apply]
    simp
  have haddr : ∀ (U : UnitaryOp (ZMod 2) (Fin 1)), U ∈ cliffordHierarchy (Fin 1) 2 →
      IsAddressable B (oneLocalCliffordSet (Fin 2)) U := by
    intro U hU t
    let j₀ : Fin 2 := finCongr hk (t 0)
    let f : Fin 2 → UnitaryOp (ZMod 2) (Fin 1) :=
      fun j ↦ if j = j₀ then U else LinearIsometryEquiv.refl ℂ _
    refine ⟨tensorOneLocal f, ⟨⟨f, rfl⟩,
        (tensorOneLocal_mem_cliffordHierarchy_iff 2 (by omega) f).mpr fun j ↦ by
          dsimp only [f]; split_ifs
          · exact hU
          · exact refl_mem_cliffordHierarchy 2⟩,
      fun ψ _ ↦ by rw [hcodespace]; trivial, fun ψ ↦ ?_⟩
    ext y
    rw [tensorOneLocal_apply, hB_encode (placeUnitary t U ψ) y, placeUnitary_apply_sum]
    have hprod_eq : ∀ x : Fin 2 → ZMod 2,
        (∏ j : Fin 2, (f j (EuclideanSpace.single (fun _ ↦ x j) 1)).ofLp (fun _ ↦ y j)) =
          if ∀ j : Fin 2, j ≠ j₀ → x j = y j then
            (U (EuclideanSpace.single (fun _ ↦ x j₀) 1)).ofLp (fun _ ↦ y j₀)
          else 0 := by
      intro x
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j₀)]
      have hfj0 : f j₀ = U := by simp [f]
      rw [hfj0]
      by_cases hall : ∀ j : Fin 2, j ≠ j₀ → x j = y j
      · have hrest : ∏ j ∈ Finset.univ.erase j₀,
            (f j (EuclideanSpace.single (fun _ ↦ x j) 1)).ofLp (fun _ ↦ y j) = 1 := by
          refine Finset.prod_eq_one fun j hj ↦ ?_
          have hne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
          simp [f, hne, hall j hne]
        rw [hrest, mul_one, ite_eq_left_of_eq_true _ _ (eq_true hall)]
      · have hrest : ∏ k ∈ Finset.univ.erase j₀,
            (f k (EuclideanSpace.single (fun _ ↦ x k) 1)).ofLp (fun _ ↦ y k) = 0 := by
          push Not at hall
          obtain ⟨j, hne, hxy⟩ := hall
          refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩) ?_
          have hfun : (fun _ : Fin 1 ↦ y j) ≠ (fun _ : Fin 1 ↦ x j) := fun h ↦
            hxy (congrFun h 0).symm
          simp [f, hne, hfun]
        rw [hrest, mul_zero, ite_eq_right_of_eq_false _ _ (eq_false hall)]
    simp_rw [hprod_eq, hB_encode ψ]
    let emb : (Fin 1 → ZMod 2) ↪ (Fin 2 → ZMod 2) :=
      ⟨fun a ↦ Function.update y j₀ (a 0), fun a₁ a₂ h ↦ by
        ext i; fin_cases i
        have := congrFun h j₀; simpa using this⟩
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))]
    · rw [Finset.sum_image (fun a₁ _ a₂ _ h ↦ emb.injective h)]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hall : ∀ j : Fin 2, j ≠ j₀ → emb a j = y j := fun j hj ↦
        Function.update_of_ne hj (a 0) y
      rw [ite_eq_left_of_eq_true _ _ (eq_true hall)]
      have ha_eq : (fun _ : Fin 1 ↦ emb a j₀) = a := by
        ext i; fin_cases i; exact Function.update_self j₀ (a 0) y
      have hy_eq : (fun _ : Fin 1 ↦ y j₀) = (y ∘ finCongr hk) ∘ t := by
        ext i; fin_cases i; rfl
      have hmerge : emb a ∘ finCongr hk = mergeTuple t a (y ∘ finCongr hk) := by
        ext i
        by_cases hi : i = t 0
        · subst hi
          have h1 : (emb a ∘ finCongr hk) (t 0) = a 0 := by
            change Function.update y j₀ (a 0) j₀ = a 0
            exact Function.update_self j₀ (a 0) y
          rw [h1, mergeTuple_apply_emb]
        · have hnot : i ∉ Finset.univ.image t := by
            intro hm; obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hm
            exact hi (by rw [Subsingleton.elim x 0])
          rw [mergeTuple_apply_not_mem t a _ hnot]
          have hne : finCongr hk i ≠ j₀ := fun h ↦ hi ((finCongr hk).injective h)
          exact Function.update_of_ne hne (a 0) y
      rw [ha_eq, hy_eq, hmerge]
    · intro x _ hx
      by_cases hall : ∀ j : Fin 2, j ≠ j₀ → x j = y j
      · exfalso; apply hx
        refine Finset.mem_image.mpr ⟨fun _ ↦ x j₀, Finset.mem_univ _, ?_⟩
        ext j; by_cases hj : j = j₀
        · subst hj; exact Function.update_self j₀ (x j₀) y
        · exact (Function.update_of_ne hj (x j₀) y).trans (hall j hj).symm
      · simp [hall]
  exact ⟨hk, hd, hrate, B,
    haddr gateH1 (SmallClifford.toUnitary_H ▸ SmallClifford.H.toUnitary_mem_clifford),
    haddr gatePH1 (SmallClifford.toUnitary_PH ▸ SmallClifford.PH.toUnitary_mem_clifford),
    haddr gateHP1 (SmallClifford.toUnitary_HP ▸ SmallClifford.HP.toUnitary_mem_clifford)⟩

end Section42Impossibility

end Papers.arxiv_2502_13889
