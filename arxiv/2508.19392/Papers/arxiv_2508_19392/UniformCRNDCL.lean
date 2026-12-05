module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melissa Antonelli, Arnaud Durand, Juha
   Kontinen, "Towards New Characterizations of Small Circuit Classes via Discrete Ordinary
   Differential Equations", arXiv:2508.19392, https://arxiv.org/abs/2508.19392, DOI:
   https://doi.org/10.1016/j.tcs.2025.115655. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_19392.UniformCRNDef

/-!
# Linear-Time Direct-Connection Uniformity for the `CRN` Circuit Construction

Proves that every direct-connection query (`size`, `outLen`, `gateKind`, `gateArity`, `gateWire`,
`outWire`) of `CRNCircuitBuilder.C` is computable in linear time (`ComputableInDegree ... 1 1`),
yielding `CRNCircuitBuilder.linearCircWitness`.
-/

public section

namespace Papers.arxiv_2508_19392

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Turing Turing.MultiTapeTM

namespace CRNCircuitBuilder

variable {σ : Signature} {I : Interpretation σ Bool} {kindOf : σ.Op → ℕ} {p : ℕ}
variable (D : CRNCircuitBuilder σ I kindOf p)

theorem cid_outLen : ComputableInDegree D.outLen encNat encNat 1 1 :=
  (ComputableInDegree.natAdd.comp (ComputableInDegree.id'.prod D.hWg.cid_outLen)).mono

theorem cid_b2 : ComputableInDegree D.b2 encNat encNat 1 1 :=
  (ComputableInDegree.natAdd.comp
    ((ComputableInDegree.const 1).prod ComputableInDegree.id')).mono

theorem cid_b3 : ComputableInDegree D.b3 encNat encNat 1 1 :=
  (ComputableInDegree.natAdd.comp ((ComputableInDegree.const 2).prod (cid_constMul 2))).mono

theorem cid_b4 : ComputableInDegree D.b4 encNat encNat 1 1 :=
  (ComputableInDegree.natAdd.comp (D.cid_b3.prod D.hWg.cid_size)).mono

theorem cid_nSh : ComputableInDegree (fun n => n * D.Sh n) encNat encNat 1 1 :=
  ((cid_shiftLeftByEll D.Ks D.Ks).comp
    (ComputableInDegree.id'.prod ComputableInDegree.id')).mono

theorem cid_b5 : ComputableInDegree D.b5 encNat encNat 1 1 :=
  (ComputableInDegree.natAdd.comp (D.cid_b4.prod D.cid_nSh)).mono

theorem cid_b6 : ComputableInDegree D.b6 encNat encNat 1 1 :=
  (ComputableInDegree.natAdd.comp (D.cid_b5.prod D.cid_nSh)).mono

theorem cid_b7 : ComputableInDegree D.b7 encNat encNat 1 1 :=
  (ComputableInDegree.natAdd.comp (D.cid_b6.prod (cid_constMul 4))).mono

theorem cid_outSn : ComputableInDegree (fun n => D.outLen n * D.Sn n) encNat encNat 1 1 :=
  (((cid_shiftLeftByEll 1 1).comp (D.cid_outLen.prod ComputableInDegree.id')).mono
    (d' := 1) (e' := 1)).of_enc_eq fun n => by simp [Sn_eq, one_mul]

theorem cid_b8 : ComputableInDegree D.b8 encNat encNat 1 1 :=
  (ComputableInDegree.natAdd.comp (D.cid_b7.prod D.cid_outSn)).mono

theorem cid_S : ComputableInDegree D.S encNat encNat 1 1 :=
  (ComputableInDegree.natAdd.comp (D.cid_b8.prod D.cid_outLen)).mono

private theorem two_pow_eq_Sh (n : ℕ) : 2 ^ (D.Ks * ell n + D.Ks) = D.Sh n := rfl

private theorem two_pow_eq_Sn (n : ℕ) : 2 ^ (1 * ell n + 1) = D.Sn n := by
  simp [Sn_eq, one_mul]

private theorem C_eq_fun : D.C = fun n => ⟨mkProgram (D.S n) (D.linesF n), D.outsF n⟩ :=
  funext D.C_eq

private theorem eq_of_dite_ite_S {n g : ℕ} {f : g < D.S n → ℕ} {rhs : ℕ}
    (h : ∀ hgS : g < D.S n, f hgS = rhs) :
    (if hgS : g < D.S n then f hgS else 0) =
      if decide (g < D.S n) then rhs else 0 := by
  by_cases hgS : g < D.S n
  · rw [dite_eq_left hgS, ite_eq_left (decide_eq_true hgS)]; exact h hgS
  · rw [dite_eq_right hgS, ite_eq_right (by simp [hgS])]

private theorem cid_dispatch {α : Type} {encIn : α ↪ List Bool}
    {fg fn f0 f1 f2 f3 f4 f5 f6 f7 f8 : α → ℕ}
    (hg : ComputableInDegree fg encIn encNat 1 1)
    (hn : ComputableInDegree fn encIn encNat 1 1)
    (h0 : ComputableInDegree f0 encIn encNat 1 1)
    (h1 : ComputableInDegree f1 encIn encNat 1 1)
    (h2 : ComputableInDegree f2 encIn encNat 1 1)
    (h3 : ComputableInDegree f3 encIn encNat 1 1)
    (h4 : ComputableInDegree f4 encIn encNat 1 1)
    (h5 : ComputableInDegree f5 encIn encNat 1 1)
    (h6 : ComputableInDegree f6 encIn encNat 1 1)
    (h7 : ComputableInDegree f7 encIn encNat 1 1)
    (h8 : ComputableInDegree f8 encIn encNat 1 1) :
    ComputableInDegree (fun x =>
      if decide (fg x < D.S (fn x)) then
        if decide (fg x = 0) then f0 x
        else if decide (fg x < D.b2 (fn x)) then f1 x
        else if decide (fg x < D.b3 (fn x)) then f2 x
        else if decide (fg x < D.b4 (fn x)) then f3 x
        else if decide (fg x < D.b5 (fn x)) then f4 x
        else if decide (fg x < D.b6 (fn x)) then f5 x
        else if decide (fg x < D.b7 (fn x)) then f6 x
        else if decide (fg x < D.b8 (fn x)) then f7 x
        else f8 x
      else 0) encIn encNat 1 1 := by
  have hltS := (cid_natLt.comp (hg.prod (D.cid_S.comp hn))).mono (d' := 1) (e' := 1)
  have heq0 := (cid_natEq.comp (hg.prod (ComputableInDegree.const 0))).mono (d' := 1) (e' := 1)
  have hlt2 := (cid_natLt.comp (hg.prod (D.cid_b2.comp hn))).mono (d' := 1) (e' := 1)
  have hlt3 := (cid_natLt.comp (hg.prod (D.cid_b3.comp hn))).mono (d' := 1) (e' := 1)
  have hlt4 := (cid_natLt.comp (hg.prod (D.cid_b4.comp hn))).mono (d' := 1) (e' := 1)
  have hlt5 := (cid_natLt.comp (hg.prod (D.cid_b5.comp hn))).mono (d' := 1) (e' := 1)
  have hlt6 := (cid_natLt.comp (hg.prod (D.cid_b6.comp hn))).mono (d' := 1) (e' := 1)
  have hlt7 := (cid_natLt.comp (hg.prod (D.cid_b7.comp hn))).mono (d' := 1) (e' := 1)
  have hlt8 := (cid_natLt.comp (hg.prod (D.cid_b8.comp hn))).mono (d' := 1) (e' := 1)
  exact (cid_ite hltS
    (cid_ite heq0 h0 (cid_ite hlt2 h1 (cid_ite hlt3 h2 (cid_ite hlt4 h3
      (cid_ite hlt5 h4 (cid_ite hlt6 h5 (cid_ite hlt7 h6 (cid_ite hlt8 h7 h8))))))))
    (ComputableInDegree.const 0)).mono

theorem cid_kind : ComputableInDegree (fun q : ℕ × ℕ => circGateKind kindOf D.C q.2 q.1)
    (encPair encNat encNat) encNat 1 1 := by
  have hg : ComputableInDegree (fun q : ℕ × ℕ => q.1) (encPair encNat encNat) encNat 1 1 :=
    ComputableInDegree.fst encNat encNat
  have hn : ComputableInDegree (fun q : ℕ × ℕ => q.2) (encPair encNat encNat) encNat 1 1 :=
    ComputableInDegree.snd encNat encNat
  have hCgK := (D.hWg.cid_gateKind.comp
    ((cid_natSub.comp (hg.prod (D.cid_b3.comp hn))).prod hn)).mono (d' := 1) (e' := 1)
  have hr4 := ((cid_modByPowTwoMulEll D.Ks D.Ks).comp
    ((cid_natSub.comp (hg.prod (D.cid_b4.comp hn))).prod hn)).mono (d' := 1) (e' := 1)
  have hC0K := (cid_ite (cid_natLt.comp (hr4.prod (D.hW0.cid_size.comp hn)))
    (D.hW0.cid_gateKind.comp (hr4.prod hn)) (ComputableInDegree.const 2)).mono (d' := 1) (e' := 1)
  have hr5 := ((cid_modByPowTwoMulEll D.Ks D.Ks).comp
    ((cid_natSub.comp (hg.prod (D.cid_b5.comp hn))).prod hn)).mono (d' := 1) (e' := 1)
  have hC1K := (cid_ite (cid_natLt.comp (hr5.prod (D.hW1.cid_size.comp hn)))
    (D.hW1.cid_gateKind.comp (hr5.prod hn)) (ComputableInDegree.const 2)).mono (d' := 1) (e' := 1)
  have hr6 := ((cid_modConstPow 2).comp (cid_natSub.comp (hg.prod (D.cid_b6.comp hn)))).mono (d' :=
    1) (e' := 1)
  have h6K := (cid_ite (cid_natLt.comp (hr6.prod (ComputableInDegree.const 2)))
    (ComputableInDegree.const (encMid := encNat) 1) (ComputableInDegree.const 2)).mono
      (d' := 1) (e' := 1)
  have hL7 := ((cid_modByPowTwoMulEll 1 1).comp
    ((cid_natSub.comp (hg.prod (D.cid_b7.comp hn))).prod hn)).mono (d' := 1) (e' := 1)
  have h7K := (cid_ite (cid_natLe.comp (hL7.prod hn))
    (ComputableInDegree.const (encMid := encNat) 1) (ComputableInDegree.const 2)).mono
      (d' := 1) (e' := 1)
  have hfn := D.cid_dispatch hg hn
    (ComputableInDegree.const 2).mono (ComputableInDegree.const 0).mono
    (ComputableInDegree.const 1).mono hCgK hC0K hC1K h6K h7K (ComputableInDegree.const 2).mono
  refine hfn.mono.of_enc_eq fun ⟨g, n⟩ => ?_
  congr 1; rw [D.C_eq_fun]; dsimp only [Function.comp_apply]
  rw [circGateKind_mkProgram]
  refine D.eq_of_dite_ite_S fun hgS => ?_
  generalize hl : D.linesF n ⟨g, hgS⟩ = l
  dsimp only [linesF_eq_blocks] at hl
  by_cases hg0 : g = 0
  · rw [dite_eq_left hg0] at hl; subst l; simp [hg0, D.hKind]
  · rw [dite_eq_right hg0] at hl; rw [ite_eq_right (by simp [hg0])]
    by_cases hg1 : g < D.b2 n
    · rw [dite_eq_left hg1] at hl; subst l; simp [hg1, D.hKind]
    · rw [dite_eq_right hg1] at hl; rw [ite_eq_right (by simp [hg1])]
      by_cases hg2 : g < D.b3 n
      · rw [dite_eq_left hg2] at hl; subst l; rw [ite_eq_left (decide_eq_true hg2)]
        split_ifs <;> simp [D.hKind]
      · rw [dite_eq_right hg2] at hl; rw [ite_eq_right (by simp [hg2])]
        by_cases hg3 : g < D.b4 n
        · rw [dite_eq_left hg3] at hl; subst l; rw [ite_eq_left (decide_eq_true hg3)]
          rw [circGateKind_eq_dite]; rw [dite_eq_left (by dsimp [b4_eq] at hg3; omega)]
        · rw [dite_eq_right hg3] at hl; rw [ite_eq_right (by simp [hg3])]
          by_cases hg4 : g < D.b5 n
          · rw [dite_eq_left hg4] at hl; rw [ite_eq_left (decide_eq_true hg4)]
            dsimp only [D.two_pow_eq_Sh]
            by_cases hr : (g - D.b4 n) % D.Sh n < (D.C0 n).size
            · rw [dite_eq_left hr] at hl; subst l; rw [ite_eq_left (by simp [hr])]
              rw [circGateKind_eq_dite]; rw [dite_eq_left hr]
            · rw [dite_eq_right hr] at hl; subst l; rw [ite_eq_right (by simp [hr]), D.hKind]; rfl
          · rw [dite_eq_right hg4] at hl; rw [ite_eq_right (by simp [hg4])]
            by_cases hg5 : g < D.b6 n
            · rw [dite_eq_left hg5] at hl; rw [ite_eq_left (decide_eq_true hg5)]
              dsimp only [D.two_pow_eq_Sh]
              by_cases hr : (g - D.b5 n) % D.Sh n < (D.C1 n).size
              · rw [dite_eq_left hr] at hl; subst l; rw [ite_eq_left (by simp [hr])]
                rw [circGateKind_eq_dite]; rw [dite_eq_left hr]
              · rw [dite_eq_right hr] at hl; subst l
                rw [ite_eq_right (by simp [hr]), D.hKind]; rfl
            · rw [dite_eq_right hg5] at hl; rw [ite_eq_right (by simp [hg5])]
              by_cases hg6 : g < D.b7 n
              · rw [dite_eq_left hg6] at hl; rw [ite_eq_left (decide_eq_true hg6)]
                by_cases hr0 : (g - D.b6 n) % 4 = 0
                · rw [dite_eq_left hr0] at hl; subst l; simp [hr0, D.hKind]
                · rw [dite_eq_right hr0] at hl
                  by_cases hr1 : (g - D.b6 n) % 4 = 1
                  · rw [dite_eq_left hr1] at hl; subst l; simp [hr1, D.hKind]
                  · rw [dite_eq_right hr1] at hl
                    by_cases hr2 : (g - D.b6 n) % 4 = 2
                    · rw [dite_eq_left hr2] at hl; subst l; simp [hr2, D.hKind]
                    · rw [dite_eq_right hr2] at hl; subst l
                      have h3 : (g - D.b6 n) % 4 = 3 := by omega
                      simp [h3, D.hKind]
              · rw [dite_eq_right hg6] at hl; rw [ite_eq_right (by simp [hg6])]
                by_cases hg7 : g < D.b8 n
                · rw [dite_eq_left hg7] at hl; rw [ite_eq_left (decide_eq_true hg7)]
                  simp only [D.two_pow_eq_Sn]
                  by_cases hL : (g - D.b7 n) % D.Sn n ≤ n
                  · rw [dite_eq_left hL] at hl; subst l; simp [hL, D.hKind]
                  · rw [dite_eq_right hL] at hl; subst l; simp [hL, D.hKind]
                · rw [dite_eq_right hg7] at hl; subst l; simp [hg7, D.hKind]

theorem cid_arity : ComputableInDegree (fun q : ℕ × ℕ => circGateArity D.C q.2 q.1)
    (encPair encNat encNat) encNat 1 1 := by
  have hg : ComputableInDegree (fun q : ℕ × ℕ => q.1) (encPair encNat encNat) encNat 1 1 :=
    ComputableInDegree.fst encNat encNat
  have hn : ComputableInDegree (fun q : ℕ × ℕ => q.2) (encPair encNat encNat) encNat 1 1 :=
    ComputableInDegree.snd encNat encNat
  have hL2 := (cid_natSub.comp (hg.prod (D.cid_b2.comp hn))).mono (d' := 1) (e' := 1)
  have h2A := (cid_ite (cid_natEq.comp (hL2.prod (ComputableInDegree.const 0)))
    hn (cid_natSub.comp (hn.prod (cid_natSub.comp (hL2.prod (ComputableInDegree.const 1)))))).mono
      (d' := 1) (e' := 1)
  have hCgA := (D.hWg.cid_gateArity.comp
    ((cid_natSub.comp (hg.prod (D.cid_b3.comp hn))).prod hn)).mono (d' := 1) (e' := 1)
  have hr4 := ((cid_modByPowTwoMulEll D.Ks D.Ks).comp
    ((cid_natSub.comp (hg.prod (D.cid_b4.comp hn))).prod hn)).mono (d' := 1) (e' := 1)
  have hC0A := (cid_ite (cid_natLt.comp (hr4.prod (D.hW0.cid_size.comp hn)))
    (D.hW0.cid_gateArity.comp (hr4.prod hn)) (ComputableInDegree.const 0)).mono (d' := 1) (e' := 1)
  have hr5 := ((cid_modByPowTwoMulEll D.Ks D.Ks).comp
    ((cid_natSub.comp (hg.prod (D.cid_b5.comp hn))).prod hn)).mono (d' := 1) (e' := 1)
  have hC1A := (cid_ite (cid_natLt.comp (hr5.prod (D.hW1.cid_size.comp hn)))
    (D.hW1.cid_gateArity.comp (hr5.prod hn)) (ComputableInDegree.const 0)).mono (d' := 1) (e' := 1)
  have hr6 := ((cid_modConstPow 2).comp (cid_natSub.comp (hg.prod (D.cid_b6.comp hn)))).mono (d' :=
    1) (e' := 1)
  have h6A := (cid_ite (cid_natLt.comp (hr6.prod (ComputableInDegree.const 3)))
    (ComputableInDegree.const (encMid := encNat) 2) (ComputableInDegree.const 0)).mono
      (d' := 1) (e' := 1)
  have hL7 := ((cid_modByPowTwoMulEll 1 1).comp
    ((cid_natSub.comp (hg.prod (D.cid_b7.comp hn))).prod hn)).mono (d' := 1) (e' := 1)
  have h7A := (cid_ite (cid_natLe.comp (hL7.prod hn))
    (ComputableInDegree.const (encMid := encNat) 2) (ComputableInDegree.const 0)).mono
      (d' := 1) (e' := 1)
  have hn1 := (ComputableInDegree.natAdd.comp (hn.prod (ComputableInDegree.const 1))).mono (d' :=
    1) (e' := 1)
  have hfn := D.cid_dispatch hg hn
    (ComputableInDegree.const 0).mono (ComputableInDegree.const 1).mono
    h2A hCgA hC0A hC1A h6A h7A hn1
  refine hfn.mono.of_enc_eq fun ⟨g, n⟩ => ?_
  congr 1; rw [D.C_eq_fun]; dsimp only [Function.comp_apply]
  rw [circGateArity_mkProgram]
  refine D.eq_of_dite_ite_S fun hgS => ?_
  have har : ∀ op, σ.Arity (D.φ op) = op.arity := fun op => D.φ.arity_eq op
  generalize hl : D.linesF n ⟨g, hgS⟩ = l
  dsimp only [linesF_eq_blocks] at hl
  by_cases hg0 : g = 0
  · rw [dite_eq_left hg0] at hl; subst l; simp [hg0, har]
  · rw [dite_eq_right hg0] at hl; rw [ite_eq_right (by simp [hg0])]
    by_cases hg1 : g < D.b2 n
    · rw [dite_eq_left hg1] at hl; subst l; simp [hg1, har]
    · rw [dite_eq_right hg1] at hl; rw [ite_eq_right (by simp [hg1])]
      by_cases hg2 : g < D.b3 n
      · rw [dite_eq_left hg2] at hl; rw [ite_eq_left (decide_eq_true hg2)]
        by_cases hL0 : g - D.b2 n = 0
        · rw [dite_eq_left hL0] at hl; subst l; simp [hL0, har]
        · rw [dite_eq_right hL0] at hl; subst l; simp [hL0, har]
      · rw [dite_eq_right hg2] at hl; rw [ite_eq_right (by simp [hg2])]
        by_cases hg3 : g < D.b4 n
        · rw [dite_eq_left hg3] at hl; subst l; rw [ite_eq_left (decide_eq_true hg3)]
          rw [circGateArity_eq_dite]; rw [dite_eq_left (by dsimp [b4_eq] at hg3; omega)]
        · rw [dite_eq_right hg3] at hl; rw [ite_eq_right (by simp [hg3])]
          by_cases hg4 : g < D.b5 n
          · rw [dite_eq_left hg4] at hl; rw [ite_eq_left (decide_eq_true hg4)]
            dsimp only [D.two_pow_eq_Sh]
            by_cases hr : (g - D.b4 n) % D.Sh n < (D.C0 n).size
            · rw [dite_eq_left hr] at hl; subst l; rw [ite_eq_left (by simp [hr])]
              rw [circGateArity_eq_dite]; rw [dite_eq_left hr]
            · rw [dite_eq_right hr] at hl; subst l
              rw [ite_eq_right (by simp [hr]), har]
          · rw [dite_eq_right hg4] at hl; rw [ite_eq_right (by simp [hg4])]
            by_cases hg5 : g < D.b6 n
            · rw [dite_eq_left hg5] at hl; rw [ite_eq_left (decide_eq_true hg5)]
              dsimp only [D.two_pow_eq_Sh]
              by_cases hr : (g - D.b5 n) % D.Sh n < (D.C1 n).size
              · rw [dite_eq_left hr] at hl; subst l; rw [ite_eq_left (by simp [hr])]
                rw [circGateArity_eq_dite]; rw [dite_eq_left hr]
              · rw [dite_eq_right hr] at hl; subst l
                rw [ite_eq_right (by simp [hr]), har]
            · rw [dite_eq_right hg5] at hl; rw [ite_eq_right (by simp [hg5])]
              by_cases hg6 : g < D.b7 n
              · rw [dite_eq_left hg6] at hl; rw [ite_eq_left (decide_eq_true hg6)]
                by_cases hr0 : (g - D.b6 n) % 4 = 0
                · rw [dite_eq_left hr0] at hl; subst l; simp [hr0, har]
                · rw [dite_eq_right hr0] at hl
                  by_cases hr1 : (g - D.b6 n) % 4 = 1
                  · rw [dite_eq_left hr1] at hl; subst l; simp [hr1, har]
                  · rw [dite_eq_right hr1] at hl
                    by_cases hr2 : (g - D.b6 n) % 4 = 2
                    · rw [dite_eq_left hr2] at hl; subst l; simp [hr2, har]
                    · rw [dite_eq_right hr2] at hl; subst l
                      have h3 : (g - D.b6 n) % 4 = 3 := by omega
                      simp [h3, har]
              · rw [dite_eq_right hg6] at hl; rw [ite_eq_right (by simp [hg6])]
                by_cases hg7 : g < D.b8 n
                · rw [dite_eq_left hg7] at hl; rw [ite_eq_left (decide_eq_true hg7)]
                  simp only [D.two_pow_eq_Sn]
                  by_cases hL : (g - D.b7 n) % D.Sn n ≤ n
                  · rw [dite_eq_left hL] at hl; subst l; simp [hL, har]
                  · rw [dite_eq_right hL] at hl; subst l; simp [hL, har]
                · rw [dite_eq_right hg7] at hl; subst l; simp [hg7, har]

theorem cid_wire : ComputableInDegree (fun q : (ℕ × ℕ) × ℕ => circGateWire D.C q.2 q.1.1 q.1.2)
    (encPair (encPair encNat encNat) encNat) encNat 1 1 := by
  let enc2 := encPair encNat encNat
  let enc3 := encPair enc2 encNat
  have hg : ComputableInDegree (fun x : (ℕ × ℕ) × ℕ => x.1.1) enc3 encNat 1 1 :=
    ((ComputableInDegree.fst encNat encNat).comp (ComputableInDegree.fst enc2 encNat)).mono
  have ha : ComputableInDegree (fun x : (ℕ × ℕ) × ℕ => x.1.2) enc3 encNat 1 1 :=
    ((ComputableInDegree.snd encNat encNat).comp (ComputableInDegree.fst enc2 encNat)).mono
  have hn : ComputableInDegree (fun x : (ℕ × ℕ) × ℕ => x.2) enc3 encNat 1 1 :=
    ComputableInDegree.snd enc2 encNat
  have hp1n : ComputableInDegree (fun x : (ℕ × ℕ) × ℕ => (p + 1) * x.2) enc3 encNat 1 1 :=
    ((cid_constMul (p + 1)).comp hn).mono
  have hpn : ComputableInDegree (fun x : (ℕ × ℕ) × ℕ => p * x.2) enc3 encNat 1 1 :=
    ((cid_constMul p).comp hn).mono
  have h0w : ComputableInDegree (fun x : (ℕ × ℕ) × ℕ => (p + 1) * x.2 + 0) enc3 encNat 1 1 :=
    (ComputableInDegree.natAdd.comp (hp1n.prod (ComputableInDegree.const 0))).mono
  have mkShiftW : ∀ (fw fk : ((ℕ × ℕ) × ℕ) → ℕ),
      ComputableInDegree fw enc3 encNat 1 1 → ComputableInDegree fk enc3 encNat 1 1 →
      ComputableInDegree (fun x =>
        if fw x < x.2 then
          if fw x + fk x + 1 < x.2 then fw x + fk x + 1 else (p + 1) * x.2 + 0
        else fw x) enc3 encNat 1 1 := fun fw fk hfw hfk => by
    have hsum := (ComputableInDegree.natAdd.comp
      ((ComputableInDegree.natAdd.comp (hfw.prod hfk)).prod (ComputableInDegree.const 1))).mono
        (d' := 1) (e' := 1)
    exact ((cid_ite (cid_natLt.comp (hfw.prod hn))
      (cid_ite (cid_natLt.comp (hsum.prod hn)) hsum h0w) hfw).mono (d' := 1) (e' := 1)).of_enc_eq
      fun x => by congr 1; simp only [Function.comp_apply, decide_eq_true_eq]
  have mkOut0 : ∀ (fk : ((ℕ × ℕ) × ℕ) → ℕ) (hfk : ComputableInDegree fk enc3 encNat 1 1),
      ComputableInDegree (fun x =>
        if 0 < D.outLen0 x.2 then
          let w := circOutWire D.C0 x.2 0
          if w < (p + 1) * x.2 then
            if w < x.2 then
              if w + fk x + 1 < x.2 then w + fk x + 1 else (p + 1) * x.2 + 0
            else w
          else (p + 1) * x.2 + (D.b4 x.2 + fk x * D.Sh x.2 + (w - (p + 1) * x.2))
        else (p + 1) * x.2 + 0) enc3 encNat 1 1 := fun fk hfk => by
    have hw := (D.hW0.cid_outWire.comp ((ComputableInDegree.const 0).prod hn)).mono (d' := 1) (e' :=
      1)
    have hcond := (cid_natLt.comp
      ((ComputableInDegree.const 0).prod (D.hW0.cid_outLen.comp hn))).mono (d' := 1) (e' := 1)
    have hwlt := (cid_natLt.comp (hw.prod hp1n)).mono (d' := 1) (e' := 1)
    have hshIn := mkShiftW _ fk hw hfk
    have hkSh := ((cid_shiftLeftByEll D.Ks D.Ks).comp (hfk.prod hn)).mono (d' := 1) (e' := 1)
    have hgate := (ComputableInDegree.natAdd.comp (hp1n.prod
      (ComputableInDegree.natAdd.comp
        ((ComputableInDegree.natAdd.comp ((D.cid_b4.comp hn).prod hkSh)).prod
          (cid_natSub.comp (hw.prod hp1n)))))).mono (d' := 1) (e' := 1)
    exact ((cid_ite hcond (cid_ite hwlt hshIn hgate) h0w).mono (d' := 1) (e' := 1)).of_enc_eq
      fun x => by congr 1; simp only [Function.comp_apply, decide_eq_true_eq, Sh_eq]
  have mkOut1 : ∀ (fk : ((ℕ × ℕ) × ℕ) → ℕ) (hfk : ComputableInDegree fk enc3 encNat 1 1),
      ComputableInDegree (fun x =>
        if 0 < D.outLen1 x.2 then
          let w := circOutWire D.C1 x.2 0
          if w < (p + 1) * x.2 then
            if w < x.2 then
              if w + fk x + 1 < x.2 then w + fk x + 1 else (p + 1) * x.2 + 0
            else w
          else (p + 1) * x.2 + (D.b5 x.2 + fk x * D.Sh x.2 + (w - (p + 1) * x.2))
        else (p + 1) * x.2 + 0) enc3 encNat 1 1 := fun fk hfk => by
    have hw := (D.hW1.cid_outWire.comp ((ComputableInDegree.const 0).prod hn)).mono (d' := 1) (e' :=
      1)
    have hcond := (cid_natLt.comp
      ((ComputableInDegree.const 0).prod (D.hW1.cid_outLen.comp hn))).mono (d' := 1) (e' := 1)
    have hwlt := (cid_natLt.comp (hw.prod hp1n)).mono (d' := 1) (e' := 1)
    have hshIn := mkShiftW _ fk hw hfk
    have hkSh := ((cid_shiftLeftByEll D.Ks D.Ks).comp (hfk.prod hn)).mono (d' := 1) (e' := 1)
    have hgate := (ComputableInDegree.natAdd.comp (hp1n.prod
      (ComputableInDegree.natAdd.comp
        ((ComputableInDegree.natAdd.comp ((D.cid_b5.comp hn).prod hkSh)).prod
          (cid_natSub.comp (hw.prod hp1n)))))).mono (d' := 1) (e' := 1)
    exact ((cid_ite hcond (cid_ite hwlt hshIn hgate) h0w).mono (d' := 1) (e' := 1)).of_enc_eq
      fun x => by congr 1; simp only [Function.comp_apply, decide_eq_true_eq, Sh_eq]
  have hbr1 := (cid_ite (cid_natLt.comp (ha.prod (ComputableInDegree.const 1)))
    (cid_natSub.comp (hg.prod (ComputableInDegree.const 1)))
      (ComputableInDegree.const 0)).mono (d' := 1) (e' := 1)
  have hL2 := (cid_natSub.comp (hg.prod (D.cid_b2.comp hn))).mono (d' := 1) (e' := 1)
  have hk2 := (cid_natSub.comp (hL2.prod (ComputableInDegree.const 1))).mono (d' := 1) (e' := 1)
  have hbr2 := (cid_ite (cid_natEq.comp (hL2.prod (ComputableInDegree.const 0)))
    (cid_ite (cid_natLt.comp (ha.prod hn))
      (ComputableInDegree.natAdd.comp (hp1n.prod
        (ComputableInDegree.natAdd.comp ((ComputableInDegree.const 1).prod ha))))
      (ComputableInDegree.const 0))
    (cid_ite (cid_natLt.comp (ha.prod (cid_natSub.comp (hn.prod hk2))))
      (cid_ite (cid_natEq.comp (ha.prod (ComputableInDegree.const 0))) hk2
        (ComputableInDegree.natAdd.comp (hp1n.prod
          (ComputableInDegree.natAdd.comp ((ComputableInDegree.const 1).prod
            (ComputableInDegree.natAdd.comp (hk2.prod ha)))))))
      (ComputableInDegree.const 0))).mono (d' := 1) (e' := 1)
  have hr3 := (cid_natSub.comp (hg.prod (D.cid_b3.comp hn))).mono (d' := 1) (e' := 1)
  have hw3 := (D.hWg.cid_gateWire.comp ((hr3.prod ha).prod hn)).mono (d' := 1) (e' := 1)
  have hbr3 := (cid_ite (cid_natLt.comp (ha.prod (D.hWg.cid_gateArity.comp (hr3.prod hn))))
    (cid_ite (cid_natLt.comp (hw3.prod hpn))
      (ComputableInDegree.natAdd.comp (hn.prod hw3))
      (ComputableInDegree.natAdd.comp (hp1n.prod
        (ComputableInDegree.natAdd.comp ((D.cid_b3.comp hn).prod
          (cid_natSub.comp (hw3.prod hpn)))))))
    (ComputableInDegree.const 0)).mono (d' := 1) (e' := 1)
  have hsub4 := (cid_natSub.comp (hg.prod (D.cid_b4.comp hn))).mono (d' := 1) (e' := 1)
  have hk4 := ((cid_divByPowTwoMulEll D.Ks D.Ks).comp (hsub4.prod hn)).mono (d' := 1) (e' := 1)
  have hr4 := ((cid_modByPowTwoMulEll D.Ks D.Ks).comp (hsub4.prod hn)).mono (d' := 1) (e' := 1)
  have hw4 := (D.hW0.cid_gateWire.comp ((hr4.prod ha).prod hn)).mono (d' := 1) (e' := 1)
  have hbr4 := (cid_ite (cid_natLt.comp (hr4.prod (D.hW0.cid_size.comp hn)))
    (cid_ite (cid_natLt.comp (ha.prod (D.hW0.cid_gateArity.comp (hr4.prod hn))))
      (cid_ite (cid_natLt.comp (hw4.prod hp1n))
        (mkShiftW _ _ hw4 hk4)
        (ComputableInDegree.natAdd.comp (hp1n.prod
          (ComputableInDegree.natAdd.comp
            ((ComputableInDegree.natAdd.comp ((D.cid_b4.comp hn).prod
              ((cid_shiftLeftByEll D.Ks D.Ks).comp (hk4.prod hn)))).prod
              (cid_natSub.comp (hw4.prod hp1n)))))))
      (ComputableInDegree.const 0))
    (ComputableInDegree.const 0)).mono (d' := 1) (e' := 1)
  have hsub5 := (cid_natSub.comp (hg.prod (D.cid_b5.comp hn))).mono (d' := 1) (e' := 1)
  have hk5 := ((cid_divByPowTwoMulEll D.Ks D.Ks).comp (hsub5.prod hn)).mono (d' := 1) (e' := 1)
  have hr5 := ((cid_modByPowTwoMulEll D.Ks D.Ks).comp (hsub5.prod hn)).mono (d' := 1) (e' := 1)
  have hw5 := (D.hW1.cid_gateWire.comp ((hr5.prod ha).prod hn)).mono (d' := 1) (e' := 1)
  have hbr5 := (cid_ite (cid_natLt.comp (hr5.prod (D.hW1.cid_size.comp hn)))
    (cid_ite (cid_natLt.comp (ha.prod (D.hW1.cid_gateArity.comp (hr5.prod hn))))
      (cid_ite (cid_natLt.comp (hw5.prod hp1n))
        (mkShiftW _ _ hw5 hk5)
        (ComputableInDegree.natAdd.comp (hp1n.prod
          (ComputableInDegree.natAdd.comp
            ((ComputableInDegree.natAdd.comp ((D.cid_b5.comp hn).prod
              ((cid_shiftLeftByEll D.Ks D.Ks).comp (hk5.prod hn)))).prod
              (cid_natSub.comp (hw5.prod hp1n)))))))
      (ComputableInDegree.const 0))
    (ComputableInDegree.const 0)).mono (d' := 1) (e' := 1)
  have hsub6 := (cid_natSub.comp (hg.prod (D.cid_b6.comp hn))).mono (d' := 1) (e' := 1)
  have hj6 := ((cid_divConstPow 2).comp hsub6).mono (d' := 1) (e' := 1)
  have hr6 := ((cid_modConstPow 2).comp hsub6).mono (d' := 1) (e' := 1)
  have h6_r0 := (cid_ite (cid_natLt.comp (ha.prod (ComputableInDegree.const 2)))
    (cid_ite (cid_natEq.comp (ha.prod (ComputableInDegree.const 0))) hj6 (mkOut1 _ hj6))
    (ComputableInDegree.const 0)).mono (d' := 1) (e' := 1)
  have h6_r1 := (cid_ite (cid_natLt.comp (ha.prod (ComputableInDegree.const 2)))
    (cid_ite (cid_natEq.comp (ha.prod (ComputableInDegree.const 0)))
      (ComputableInDegree.natAdd.comp (hp1n.prod
        (ComputableInDegree.natAdd.comp ((ComputableInDegree.const 1).prod hj6))))
      (mkOut0 _ hj6))
    (ComputableInDegree.const 0)).mono (d' := 1) (e' := 1)
  have h6_r2 := (cid_ite (cid_natLt.comp (ha.prod (ComputableInDegree.const 2)))
    (cid_ite (cid_natEq.comp (ha.prod (ComputableInDegree.const 0)))
      (ComputableInDegree.natAdd.comp (hp1n.prod
        (ComputableInDegree.natAdd.comp ((D.cid_b6.comp hn).prod ((cid_constMul 4).comp hj6)))))
      (ComputableInDegree.natAdd.comp (hp1n.prod
        (ComputableInDegree.natAdd.comp
          ((ComputableInDegree.natAdd.comp
            ((D.cid_b6.comp hn).prod ((cid_constMul 4).comp hj6))).prod
            (ComputableInDegree.const 1))))))
    (ComputableInDegree.const 0)).mono (d' := 1) (e' := 1)
  have hbr6 := (cid_ite (cid_natEq.comp (hr6.prod (ComputableInDegree.const 0))) h6_r0
    (cid_ite (cid_natEq.comp (hr6.prod (ComputableInDegree.const 1))) h6_r1
      (cid_ite (cid_natEq.comp (hr6.prod (ComputableInDegree.const 2))) h6_r2
        (ComputableInDegree.const 0)))).mono (d' := 1) (e' := 1)
  have hsub7 := (cid_natSub.comp (hg.prod (D.cid_b7.comp hn))).mono (d' := 1) (e' := 1)
  have hj7 := ((cid_divByPowTwoMulEll 1 1).comp (hsub7.prod hn)).mono (d' := 1) (e' := 1)
  have hL7 := ((cid_modByPowTwoMulEll 1 1).comp (hsub7.prod hn)).mono (d' := 1) (e' := 1)
  have hjl7 := (cid_natSub.comp (hj7.prod hL7)).mono (d' := 1) (e' := 1)
  have hwG7 := (D.hWg.cid_outWire.comp (hjl7.prod hn)).mono (d' := 1) (e' := 1)
  have houtG7 := (cid_ite (cid_natLt.comp (hwG7.prod hpn))
    (ComputableInDegree.natAdd.comp (hn.prod hwG7))
    (ComputableInDegree.natAdd.comp (hp1n.prod
      (ComputableInDegree.natAdd.comp ((D.cid_b3.comp hn).prod
        (cid_natSub.comp (hwG7.prod hpn))))))).mono (d' := 1) (e' := 1)
  have hbr7 := (cid_ite (cid_natLe.comp (hL7.prod hn))
    (cid_ite (cid_natLt.comp (ha.prod (ComputableInDegree.const 2)))
      (cid_ite (cid_natEq.comp (ha.prod (ComputableInDegree.const 0)))
        (ComputableInDegree.natAdd.comp (hp1n.prod
          (ComputableInDegree.natAdd.comp ((D.cid_b2.comp hn).prod hL7))))
        (cid_ite (cid_natLt.comp (hj7.prod hL7))
          (ComputableInDegree.natAdd.comp (hp1n.prod
            (ComputableInDegree.natAdd.comp
              ((ComputableInDegree.natAdd.comp
                ((D.cid_b6.comp hn).prod ((cid_constMul 4).comp hj7))).prod
                (ComputableInDegree.const 2)))))
          (cid_ite (cid_natLt.comp (hjl7.prod (D.hWg.cid_outLen.comp hn))) houtG7 h0w)))
      (ComputableInDegree.const 0))
    (ComputableInDegree.const 0)).mono (d' := 1) (e' := 1)
  have hj8 := (cid_natSub.comp (hg.prod (D.cid_b8.comp hn))).mono (d' := 1) (e' := 1)
  have hbr8 := (cid_ite (cid_natLt.comp (ha.prod
      (ComputableInDegree.natAdd.comp (hn.prod (ComputableInDegree.const 1)))))
    (ComputableInDegree.natAdd.comp (hp1n.prod
      (ComputableInDegree.natAdd.comp
        ((ComputableInDegree.natAdd.comp ((D.cid_b7.comp hn).prod
          ((cid_shiftLeftByEll 1 1).comp (hj8.prod hn)))).prod ha))))
    (ComputableInDegree.const 0)).mono (d' := 1) (e' := 1)
  have hfn := D.cid_dispatch hg hn
    (ComputableInDegree.const 0).mono hbr1 hbr2 hbr3 hbr4 hbr5 hbr6 hbr7 hbr8
  refine hfn.mono.of_enc_eq fun ⟨⟨g, a⟩, n⟩ => ?_
  congr 1; rw [D.C_eq_fun]; dsimp only [Function.comp_apply]
  rw [circGateWire_mkProgram]
  have hShiftEnc : ∀ (k : ℕ) (idx : Fin ((p + 1) * n)),
      encodeWire (D.shiftIn n k idx) =
        if idx.val < n then
          if idx.val + k + 1 < n then idx.val + k + 1 else (p + 1) * n + 0
        else idx.val := fun k idx => by
    dsimp only [shiftIn_eq]
    by_cases h1 : idx.val < n
    · rw [ite_eq_left h1, ite_eq_left h1]
      by_cases h2 : idx.val + k + 1 < n
      · rw [dite_eq_left h2, ite_eq_left h2]; rfl
      · rw [dite_eq_right h2, ite_eq_right h2]; rfl
    · rw [ite_eq_right h1, ite_eq_right h1]; rfl
  have har : ∀ op, σ.Arity (D.φ op) = op.arity := fun op => D.φ.arity_eq op
  refine D.eq_of_dite_ite_S fun hgS => ?_
  generalize hl : D.linesF n ⟨g, hgS⟩ = l
  dsimp only [linesF_eq_blocks] at hl
  by_cases hg0 : g = 0
  · rw [dite_eq_left hg0] at hl; subst l
    rw [ite_eq_left (decide_eq_true hg0)]
    simp only [har, Unbounded.Op.arity, Nat.not_lt_zero, ↓reduceDIte]
  · rw [dite_eq_right hg0] at hl; rw [ite_eq_right (by simp [hg0])]
    by_cases hg1 : g < D.b2 n
    · rw [dite_eq_left hg1] at hl; subst l
      rw [ite_eq_left (decide_eq_true hg1)]
      simp only [har, Unbounded.Op.arity]
      by_cases ha1 : a < 1 <;> simp [ha1]
    · rw [dite_eq_right hg1] at hl; rw [ite_eq_right (by simp [hg1])]
      by_cases hg2 : g < D.b3 n
      · rw [dite_eq_left hg2] at hl; rw [ite_eq_left (decide_eq_true hg2)]
        by_cases hL0 : g - D.b2 n = 0
        · rw [dite_eq_left hL0] at hl; subst l
          rw [ite_eq_left (decide_eq_true hL0)]
          simp only [har, Unbounded.Op.arity]
          by_cases han : a < n <;> simp [han]
        · rw [dite_eq_right hL0] at hl; subst l
          rw [ite_eq_right (by simp [hL0])]
          simp only [har, Unbounded.Op.arity]
          by_cases han : a < n - (g - D.b2 n - 1)
          · rw [dite_eq_left han, ite_eq_left (decide_eq_true han)]
            by_cases ha0 : a = 0 <;> simp [ha0]
          · simp [han]
      · rw [dite_eq_right hg2] at hl; rw [ite_eq_right (by simp [hg2])]
        by_cases hg3 : g < D.b4 n
        · rw [dite_eq_left hg3] at hl; subst l; rw [ite_eq_left (decide_eq_true hg3)]
          have hrlt : g - D.b3 n < (D.Cg n).size := by dsimp [b4_eq] at hg3; omega
          have har3 : circGateArity D.Cg n (g - D.b3 n) =
              σ.Arity ((D.Cg n).program.lines ⟨g - D.b3 n, hrlt⟩).op := by
            rw [circGateArity_eq_dite]; exact dite_eq_left hrlt
          by_cases ha_lt : a < σ.Arity ((D.Cg n).program.lines ⟨g - D.b3 n, hrlt⟩).op
          · simp only [ha_lt, ↓reduceDIte, har3, decide_true, ↓reduceIte]
            have hweq : circGateWire D.Cg n (g - D.b3 n) a =
                encodeWire (((D.Cg n).program.lines ⟨g - D.b3 n, hrlt⟩).wires ⟨a, ha_lt⟩) := by
              rw [circGateWire_eq_dite]; rw [dite_eq_left hrlt, dite_eq_left ha_lt]
            simp only [hweq]
            split
            · rename_i i hw; simp [hw, i.isLt]
            · rename_i m hw
              simp only [hw, encodeWire_gate, show ¬(p * n +
                m.val < p * n) by omega,
                decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel_left]
          · simp only [ha_lt, ↓reduceDIte, har3, decide_false, Bool.false_eq_true, ↓reduceIte]
        · rw [dite_eq_right hg3] at hl; rw [ite_eq_right (by simp [hg3])]
          by_cases hg4 : g < D.b5 n
          · rw [dite_eq_left hg4] at hl; rw [ite_eq_left (decide_eq_true hg4)]
            dsimp only [D.two_pow_eq_Sh]
            by_cases hrlt : (g - D.b4 n) % D.Sh n < (D.C0 n).size
            · rw [dite_eq_left hrlt] at hl; subst l; rw [ite_eq_left (by simp [hrlt])]
              have har4 : circGateArity D.C0 n ((g - D.b4 n) % D.Sh n) =
                  σ.Arity ((D.C0 n).program.lines ⟨(g - D.b4 n) % D.Sh n, hrlt⟩).op := by
                rw [circGateArity_eq_dite]; exact dite_eq_left hrlt
              by_cases ha_lt : a < σ.Arity ((D.C0 n).program.lines
                  ⟨(g - D.b4 n) % D.Sh n, hrlt⟩).op
              · simp only [ha_lt, ↓reduceDIte, har4, decide_true, ↓reduceIte]
                have hweq : circGateWire D.C0 n ((g - D.b4 n) % D.Sh n) a =
                    encodeWire (((D.C0 n).program.lines ⟨(g - D.b4 n) % D.Sh n, hrlt⟩).wires
                      ⟨a, ha_lt⟩) := by
                  rw [circGateWire_eq_dite]; rw [dite_eq_left hrlt, dite_eq_left ha_lt]
                simp only [hweq]
                split
                · rename_i idx hw
                  rw [encodeWire_wireCastLE, hShiftEnc]
                  simp only [hw, encodeWire_input, idx.isLt, decide_true,
                    ↓reduceIte]
                · rename_i m hw
                  simp only [hw, encodeWire_gate, show ¬((p + 1) * n +
                    m.val < (p + 1) * n) by omega,
                    decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel_left]
              · simp only [ha_lt, ↓reduceDIte, har4, decide_false, Bool.false_eq_true, ↓reduceIte]
            · rw [dite_eq_right hrlt] at hl; subst l
              rw [ite_eq_right (by simp [hrlt])]
              simp only [har, Unbounded.Op.arity, Nat.not_lt_zero, ↓reduceDIte]
          · rw [dite_eq_right hg4] at hl; rw [ite_eq_right (by simp [hg4])]
            by_cases hg5 : g < D.b6 n
            · rw [dite_eq_left hg5] at hl; rw [ite_eq_left (decide_eq_true hg5)]
              dsimp only [D.two_pow_eq_Sh]
              by_cases hrlt : (g - D.b5 n) % D.Sh n < (D.C1 n).size
              · rw [dite_eq_left hrlt] at hl; subst l; rw [ite_eq_left (by simp [hrlt])]
                have har5 : circGateArity D.C1 n ((g - D.b5 n) % D.Sh n) =
                    σ.Arity ((D.C1 n).program.lines ⟨(g - D.b5 n) % D.Sh n, hrlt⟩).op := by
                  rw [circGateArity_eq_dite]; exact dite_eq_left hrlt
                by_cases ha_lt : a < σ.Arity ((D.C1 n).program.lines
                    ⟨(g - D.b5 n) % D.Sh n, hrlt⟩).op
                · simp only [ha_lt, ↓reduceDIte, har5, decide_true, ↓reduceIte]
                  have hweq : circGateWire D.C1 n ((g - D.b5 n) % D.Sh n) a =
                      encodeWire (((D.C1 n).program.lines ⟨(g - D.b5 n) % D.Sh n, hrlt⟩).wires
                        ⟨a, ha_lt⟩) := by
                    rw [circGateWire_eq_dite]; rw [dite_eq_left hrlt, dite_eq_left ha_lt]
                  simp only [hweq]
                  split
                  · rename_i idx hw
                    rw [encodeWire_wireCastLE, hShiftEnc]
                    simp only [hw, encodeWire_input, idx.isLt, decide_true,
                      ↓reduceIte]
                  · rename_i m hw
                    simp only [hw, encodeWire_gate, show ¬((p + 1) * n +
                      m.val < (p + 1) * n) by omega,
                      decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel_left]
                · simp only [ha_lt, ↓reduceDIte, har5, decide_false, Bool.false_eq_true,
                    ↓reduceIte]
              · rw [dite_eq_right hrlt] at hl; subst l
                rw [ite_eq_right (by simp [hrlt])]
                simp only [har, Unbounded.Op.arity, Nat.not_lt_zero, ↓reduceDIte]
            · rw [dite_eq_right hg5] at hl; rw [ite_eq_right (by simp [hg5])]
              by_cases hg6 : g < D.b7 n
              · rw [dite_eq_left hg6] at hl; rw [ite_eq_left (decide_eq_true hg6)]
                have h22 : (2 : ℕ) ^ 2 = 4 := rfl
                simp only [h22]
                by_cases hr0 : (g - D.b6 n) % 4 = 0
                · rw [dite_eq_left hr0] at hl; subst l
                  rw [ite_eq_left (decide_eq_true hr0)]
                  simp only [har, Unbounded.Op.arity]
                  by_cases ha2 : a < 2
                  · rw [dite_eq_left ha2, ite_eq_left (decide_eq_true ha2)]
                    by_cases ha0 : a = 0
                    · simp [ha0]
                    · simp only [Fin.val_cast, ha0, ↓reduceIte, decide_false, Bool.false_eq_true]
                      rw [encodeWire_wireCastLE]
                      dsimp only [out1W_eq]
                      by_cases ho1 : 0 < D.outLen1 n
                      · rw [dite_eq_left ho1, ite_eq_left ho1]
                        rw [circOutWire_eq_dite]; rw [dite_eq_left ho1]
                        cases (D.C1 n).outputs ⟨0, ho1⟩ with
                        | input idx =>
                          rw [encodeWire_wireCastLE, hShiftEnc]
                          simp only [encodeWire_input, idx.isLt, ↓reduceIte]
                          rfl
                        | gate m =>
                          simp only [encodeWire_gate,
                            show ¬((p + 1) * n + m.val < (p + 1) * n) by omega, ↓reduceIte,
                            Nat.add_sub_cancel_left]
                      · simp [ho1]
                  · simp [ha2]
                · rw [dite_eq_right hr0] at hl; rw [ite_eq_right (by simp [hr0])]
                  by_cases hr1 : (g - D.b6 n) % 4 = 1
                  · rw [dite_eq_left hr1] at hl; subst l
                    rw [ite_eq_left (decide_eq_true hr1)]
                    simp only [har, Unbounded.Op.arity]
                    by_cases ha2 : a < 2
                    · rw [dite_eq_left ha2, ite_eq_left (decide_eq_true ha2)]
                      by_cases ha0 : a = 0
                      · simp [ha0]
                      · simp only [Fin.val_cast, ha0, ↓reduceIte, decide_false,
                          Bool.false_eq_true]
                        rw [encodeWire_wireCastLE]
                        dsimp only [out0W_eq]
                        by_cases ho0 : 0 < D.outLen0 n
                        · rw [dite_eq_left ho0, ite_eq_left ho0]
                          rw [circOutWire_eq_dite]; rw [dite_eq_left ho0]
                          cases (D.C0 n).outputs ⟨0, ho0⟩ with
                          | input idx =>
                            rw [encodeWire_wireCastLE, hShiftEnc]
                            simp only [encodeWire_input, idx.isLt, ↓reduceIte]
                            rfl
                          | gate m =>
                            simp only [encodeWire_gate,
                              show ¬((p + 1) * n + m.val < (p + 1) * n) by omega, ↓reduceIte,
                              Nat.add_sub_cancel_left]
                        · simp [ho0]
                    · simp [ha2]
                  · rw [dite_eq_right hr1] at hl; rw [ite_eq_right (by simp [hr1])]
                    by_cases hr2 : (g - D.b6 n) % 4 = 2
                    · rw [dite_eq_left hr2] at hl; subst l
                      rw [ite_eq_left (decide_eq_true hr2)]
                      simp only [har, Unbounded.Op.arity]
                      by_cases ha2 : a < 2
                      · rw [dite_eq_left ha2, ite_eq_left (decide_eq_true ha2)]
                        by_cases ha0 : a = 0 <;> simp [ha0]
                      · simp [ha2]
                    · rw [dite_eq_right hr2] at hl; subst l
                      rw [ite_eq_right (by simp [hr2])]
                      simp only [har, Unbounded.Op.arity, Nat.not_lt_zero, ↓reduceDIte]
              · rw [dite_eq_right hg6] at hl; rw [ite_eq_right (by simp [hg6])]
                by_cases hg7 : g < D.b8 n
                · rw [dite_eq_left hg7] at hl; rw [ite_eq_left (decide_eq_true hg7)]
                  simp only [D.two_pow_eq_Sn]
                  by_cases hL : (g - D.b7 n) % D.Sn n ≤ n
                  · rw [dite_eq_left hL] at hl; subst l
                    rw [ite_eq_left (decide_eq_true hL)]
                    simp only [har, Unbounded.Op.arity]
                    by_cases ha2 : a < 2
                    · rw [dite_eq_left ha2, ite_eq_left (decide_eq_true ha2)]
                      by_cases ha0 : a = 0
                      · simp [ha0]
                      · simp only [Fin.val_cast, ha0, ↓reduceIte, decide_false,
                          Bool.false_eq_true]
                        by_cases hjl : (g - D.b7 n) / D.Sn n < (g - D.b7 n) % D.Sn n
                        · rw [dite_eq_left hjl, ite_eq_left (decide_eq_true hjl)]
                          simp
                        · rw [dite_eq_right hjl, ite_eq_right (by simp [hjl])]
                          by_cases hgl :
                              (g - D.b7 n) / D.Sn n - (g - D.b7 n) % D.Sn n < D.outLenG n
                          · rw [dite_eq_left hgl, ite_eq_left (decide_eq_true hgl),
                              encodeWire_wireCastLE]
                            dsimp only [outGW_eq]
                            rw [circOutWire_eq_dite]; rw [dite_eq_left hgl]
                            cases (D.Cg n).outputs ⟨_, hgl⟩ with
                            | input i => simp [i.isLt]
                            | gate m =>
                              simp only [encodeWire_gate, show ¬(p * n +
                                m.val < p * n) by omega,
                                decide_false, Bool.false_eq_true, ↓reduceIte,
                                Nat.add_sub_cancel_left]
                          · rw [dite_eq_right hgl, ite_eq_right (by simp [hgl])]
                            simp
                    · simp [ha2]
                  · rw [dite_eq_right hL] at hl; subst l
                    rw [ite_eq_right (by simp [hL])]
                    simp only [har, Unbounded.Op.arity, Nat.not_lt_zero, ↓reduceDIte]
                · rw [dite_eq_right hg7] at hl; subst l
                  rw [ite_eq_right (by simp [hg7])]
                  simp only [har, Unbounded.Op.arity, D.two_pow_eq_Sn]
                  by_cases ha_lt : a < n + 1 <;> simp [ha_lt]

theorem cid_outW : ComputableInDegree (fun q : ℕ × ℕ => circOutWire D.C q.2 q.1)
    (encPair encNat encNat) encNat 1 1 := by
  have hj : ComputableInDegree (fun q : ℕ × ℕ => q.1) (encPair encNat encNat) encNat 1 1 :=
    ComputableInDegree.fst encNat encNat
  have hn : ComputableInDegree (fun q : ℕ × ℕ => q.2) (encPair encNat encNat) encNat 1 1 :=
    ComputableInDegree.snd encNat encNat
  have hlt := (cid_natLt.comp (hj.prod (D.cid_outLen.comp hn))).mono (d' := 1) (e' := 1)
  have hval := (ComputableInDegree.natAdd.comp
    (((cid_constMul (p + 1)).comp hn).prod
      (ComputableInDegree.natAdd.comp ((D.cid_b8.comp hn).prod hj)))).mono (d' := 1) (e' := 1)
  refine (cid_ite hlt hval (ComputableInDegree.const 0)).mono.of_enc_eq fun ⟨j, n⟩ => ?_
  congr 1; rw [D.C_eq_fun]; dsimp only [Function.comp_apply]
  rw [circOutWire_mkProgram]
  by_cases hjlt : j < D.outLen n <;> simp [hjlt, outsF_eq]

/-- Packaged `LinearCircWitness` for `CRNCircuitBuilder.C`. -/
theorem linearCircWitness : LinearCircWitness σ kindOf D.C (D.D0 + 4) D.K' :=
  { depth_le := D.depth_le
    size_le := D.size_poly
    outLen_le := D.outLen_le
    arity_le := D.arity_le
    cid_size := D.cid_S
    cid_outLen := D.cid_outLen
    cid_gateKind := D.cid_kind
    cid_gateArity := D.cid_arity
    cid_gateWire := D.cid_wire
    cid_outWire := D.cid_outW }

end CRNCircuitBuilder

end Papers.arxiv_2508_19392
