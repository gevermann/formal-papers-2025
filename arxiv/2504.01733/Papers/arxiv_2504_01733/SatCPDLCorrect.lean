module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaolong Liang, Yì N. Wáng, "Epistemic
   Skills: Reasoning about Knowledge and Oblivion", arXiv:2504.01733,
   https://arxiv.org/abs/2504.01733, DOI: https://doi.org/10.46298/lmcs-22(2:21)2026. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_01733.SatCPDLAlg
import Mathlib.Data.Fintype.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic.Basic
import Mathlib.Tactic.Linarith

/-!
# Soundness and Completeness of `cpdlSatDecide`

Proves `cpdlSatDecide_iff : cpdlSatDecide (φ, 2 ^ φ.tokens.length) = true ↔ φ ∈ CPDLSat`.
-/

public section

namespace Papers.arxiv_2504_01733

/-! ### Soundness and completeness of `cpdlSatDecide` -/

-- Weighted structural measure making `[π₁][π₂]ψ` strictly smaller than `[π₁; π₂]ψ`.
mutual
  private def cpdlSizeF : CPDLFormula → ℕ
    | .atom _ => 1
    | .neg ψ => cpdlSizeF ψ + 1
    | .imp ψ χ => cpdlSizeF ψ + cpdlSizeF χ + 1
    | .box π ψ => cpdlSizeP π + cpdlSizeF ψ + 1

  private def cpdlSizeP : CPDLProgram → ℕ
    | .act _ => 1
    | .univ => 1
    | .test χ => cpdlSizeF χ + 1
    | .cup π₁ π₂ => cpdlSizeP π₁ + cpdlSizeP π₂ + 1
    | .seq π₁ π₂ => cpdlSizeP π₁ + cpdlSizeP π₂ + 2
    | .star π => cpdlSizeP π + 1
end

/-- Shared helper: `evalAllProgs` lookup equals `evalOneProg` on the prefix. -/
private theorem heval_mat_aux (fl progs : List (List CPDLToken)) (M : ℕ) (alive : List Bool)
    (π : CPDLProgram) (hπ : π.tokens ∈ progs) :
    (evalAllProgs fl progs M alive).getD (progs.idxOf π.tokens) [] =
      evalOneProg fl progs M alive
        ((evalAllProgs fl progs M alive).take (progs.idxOf π.tokens)) π.tokens := by
  have hlt : progs.idxOf π.tokens < progs.length := List.idxOf_lt_length_iff.mpr hπ
  have hget := (evalAllProgs_getElem_eq fl progs M alive).2 (progs.idxOf π.tokens) hlt
  have hlt' : progs.idxOf π.tokens < (evalAllProgs fl progs M alive).length := by
    rw [evalAllProgs_length]; exact hlt
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt', Option.getD_some, hget,
    List.getElem_idxOf hlt]

private theorem getD_map_range {α : Type} (n : ℕ) (f : ℕ → α) (k : ℕ) (d : α) (hk : k < n) :
    ((List.range n).map f).getD k d = f k := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk,
    Option.map_some, Option.getD_some]

private theorem cpdl_idx_lt {M x y : ℕ} (hx : x < M) (hy : y < M) : x * M + y < M * M := by
  nlinarith

private theorem cpdl_idx_div {M x y : ℕ} (hM : 0 < M) (hy : y < M) : (x * M + y) / M = x := by
  rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hM, Nat.div_eq_of_lt hy, zero_add]

private theorem cpdl_idx_mod {M x y : ℕ} (hy : y < M) : (x * M + y) % M = y := by
  rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy]

private theorem cpdl_seq_subprog_lt (φ : CPDLFormula) {α β : CPDLProgram}
    (hπ : (CPDLProgram.seq α β).tokens ∈ cpdlProgTokens φ) :
    let progs := cpdlProgTokens φ
    progs.idxOf α.tokens < progs.idxOf ((.seq, 0) :: (α.tokens ++ β.tokens)) ∧
    progs.idxOf β.tokens < progs.idxOf ((.seq, 0) :: (α.tokens ++ β.tokens)) ∧
    α.tokens ∈ progs ∧ β.tokens ∈ progs ∧
    (cpdlLens ((.seq, 0) :: (α.tokens ++ β.tokens))).getD 1 1 = α.tokens.length := by
  have hlt1 : (cpdlProgTokens φ).idxOf α.tokens <
      (cpdlProgTokens φ).idxOf ((.seq, 0) :: (α.tokens ++ β.tokens)) :=
    subprog_idxOf_lt_general φ hπ 1 (by omega)
      ⟨[(.seq, 0)], β.tokens, rfl, by simp [CPDLProgram.tokens]⟩
  have hlt2 : (cpdlProgTokens φ).idxOf β.tokens <
      (cpdlProgTokens φ).idxOf ((.seq, 0) :: (α.tokens ++ β.tokens)) :=
    subprog_idxOf_lt_general φ hπ (1 + α.tokens.length) (by omega)
      ⟨(.seq, 0) :: α.tokens, [], by simp; omega, by simp [CPDLProgram.tokens]⟩
  have hα := List.idxOf_lt_length_iff.mp (lt_trans hlt1 (List.idxOf_lt_length_iff.mpr hπ))
  have hβ := List.idxOf_lt_length_iff.mp (lt_trans hlt2 (List.idxOf_lt_length_iff.mpr hπ))
  have hl1 : (cpdlLens ((.seq, 0) :: (α.tokens ++ β.tokens))).getD 1 1 = α.tokens.length := by
    simpa [CPDLProgram.tokens] using cpdlLens_getD_prog
      (show (CPDLProgram.seq α β).tokens = [(.seq, 0)] ++ α.tokens ++ β.tokens by
        simp [CPDLProgram.tokens])
  exact ⟨hlt1, hlt2, hα, hβ, hl1⟩

private theorem evalAllProgs_inv (φ : CPDLFormula) (alive : List Bool) :
    ∀ (k : ℕ) (π : CPDLProgram), π.tokens.length ≤ k → π.tokens ∈ cpdlProgTokens φ →
      ∀ u v, u < 2 ^ φ.tokens.length → v < 2 ^ φ.tokens.length →
        ((evalAllProgs (cpdlFLTokens φ) (cpdlProgTokens φ) (2 ^ φ.tokens.length) alive).getD
          ((cpdlProgTokens φ).idxOf π.tokens) []).getD
          (u * (2 ^ φ.tokens.length) + v) false = true →
        alive.getD u false = true ∧ alive.getD v false = true ∧
          cpdlSameUniv (cpdlFLTokens φ) u v = true := by
  set M := 2 ^ φ.tokens.length
  set fl := cpdlFLTokens φ
  set progs := cpdlProgTokens φ
  have hMpos : 0 < M := Nat.two_pow_pos φ.tokens.length
  have hidx_lt : ∀ x y, x < M → y < M → x * M + y < M * M := fun _ _ => cpdl_idx_lt
  have hdiv : ∀ x y, y < M → (x * M + y) / M = x := fun _ _ => cpdl_idx_div hMpos
  have hmod : ∀ x y, y < M → (x * M + y) % M = y := fun _ _ => cpdl_idx_mod
  intro k
  induction k with
  | zero => intro π h; exact absurd h (Nat.not_le.mpr π.tokens_length_pos)
  | succ k ih =>
    intro π hlen hπ u v hu hv hmat
    rw [heval_mat_aux fl progs M alive π hπ] at hmat
    have hidx := hidx_lt u v hu hv
    have htake_get : ∀ {p : List CPDLToken} {α : CPDLProgram},
        progs.idxOf α.tokens < progs.idxOf p →
        ((evalAllProgs fl progs M alive).take (progs.idxOf p)).getD (progs.idxOf α.tokens) [] =
        (evalAllProgs fl progs M alive).getD (progs.idxOf α.tokens) [] := by
      intro p α hlt
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hlt]
    cases π with
    | act a =>
      simp only [CPDLProgram.tokens, evalOneProg_act, getD_map_range (M * M) _ _ false hidx,
        hdiv u v hv, hmod u v hv, Bool.and_eq_true, cpdlEdgeOk_def] at hmat
      exact ⟨hmat.1.1, hmat.1.2, hmat.2.1⟩
    | univ =>
      simp only [CPDLProgram.tokens, evalOneProg_univ, getD_map_range (M * M) _ _ false hidx,
        hdiv u v hv, hmod u v hv, Bool.and_eq_true] at hmat
      exact ⟨hmat.1.1, hmat.1.2, hmat.2⟩
    | test χ =>
      simp only [CPDLProgram.tokens, evalOneProg_test, getD_map_range (M * M) _ _ false hidx,
        hdiv u v hv, hmod u v hv, Bool.and_eq_true, beq_iff_eq] at hmat
      rcases hmat with ⟨⟨hal, rfl⟩, _⟩
      exact ⟨hal, hal, cpdlSameUniv_refl fl u⟩
    | cup α β =>
      have hlt1 : progs.idxOf α.tokens < progs.idxOf ((.cup, 0) :: (α.tokens ++ β.tokens)) :=
        (subprog_idxOf_lt φ hπ).1
      have hlt2 : progs.idxOf β.tokens < progs.idxOf ((.cup, 0) :: (α.tokens ++ β.tokens)) :=
        (subprog_idxOf_lt φ hπ).2
      have hα : α.tokens ∈ progs :=
        List.idxOf_lt_length_iff.mp (lt_trans hlt1 (List.idxOf_lt_length_iff.mpr hπ))
      have hβ : β.tokens ∈ progs :=
        List.idxOf_lt_length_iff.mp (lt_trans hlt2 (List.idxOf_lt_length_iff.mpr hπ))
      have hl1 : (cpdlLens ((.cup, 0) :: (α.tokens ++ β.tokens))).getD 1 1 = α.tokens.length := by
        simpa [CPDLProgram.tokens] using cpdlLens_getD_prog
          (show (CPDLProgram.cup α β).tokens = [(.cup, 0)] ++ α.tokens ++ β.tokens by
            simp [CPDLProgram.tokens])
      simp only [CPDLProgram.tokens, evalOneProg_cup, hl1, List.take_left, List.drop_left,
        htake_get hlt1, htake_get hlt2, getD_map_range (M * M) _ _ false hidx,
        Bool.or_eq_true] at hmat
      simp only [CPDLProgram.tokens, List.length_cons, List.length_append] at hlen
      rcases hmat with h1 | h2
      · exact ih α (by omega) hα u v hu hv h1
      · exact ih β (by omega) hβ u v hu hv h2
    | seq α β =>
      obtain ⟨hlt1, hlt2, hα, hβ, hl1⟩ := cpdl_seq_subprog_lt φ hπ
      simp only [CPDLProgram.tokens, evalOneProg_seq, hl1, List.take_left, List.drop_left,
        htake_get hlt1, htake_get hlt2, getD_map_range (M * M) _ _ false hidx,
        hdiv u v hv, hmod u v hv, List.any_eq_true, List.mem_range, Bool.and_eq_true] at hmat
      rcases hmat with ⟨w, hw, h1, h2⟩
      simp only [CPDLProgram.tokens, List.length_cons, List.length_append] at hlen
      have r1 := ih α (by omega) hα u w hu hw h1
      have r2 := ih β (by omega) hβ w v hw hv h2
      exact ⟨r1.1, r2.2.1, cpdlSameUniv_trans fl u w v r1.2.2 r2.2.2⟩
    | star α =>
      have hlt1 : progs.idxOf α.tokens < progs.idxOf ((.star, 0) :: α.tokens) :=
        subprog_idxOf_lt_general φ hπ 1 (by omega)
          ⟨[(.star, 0)], [], rfl, by simp [CPDLProgram.tokens]⟩
      have hα : α.tokens ∈ progs :=
        List.idxOf_lt_length_iff.mp (lt_trans hlt1 (List.idxOf_lt_length_iff.mpr hπ))
      simp only [CPDLProgram.tokens, evalOneProg_star, htake_get hlt1,
        getD_map_range (M * M) _ _ false hidx, hdiv u v hv, hmod u v hv,
        Bool.and_eq_true] at hmat
      rcases hmat with ⟨⟨hau, hav⟩, hrt⟩
      rw [warshallReflTrans_iff M _ hu hv] at hrt
      refine ⟨hau, hav, ?_⟩
      simp only [CPDLProgram.tokens, List.length_cons] at hlen
      suffices ∀ (b : Fin M),
          Relation.ReflTransGen
            (fun x y : Fin M => ((List.range (M * M)).map fun idx =>
              alive.getD (idx / M) false && alive.getD (idx % M) false &&
                ((evalAllProgs fl progs M alive).getD (progs.idxOf α.tokens) []).getD
                  idx false).getD (x.val * M + y.val) false = true) ⟨u, hu⟩ b →
          cpdlSameUniv fl u b.val = true from this ⟨v, hv⟩ hrt
      intro b hrt'
      induction hrt' with
      | refl => exact cpdlSameUniv_refl fl u
      | @tail x y _ hstep ihs =>
        have hxy := hidx_lt x.val y.val x.isLt y.isLt
        simp only [getD_map_range (M * M) _ _ false hxy, hdiv x.val y.val y.isLt,
          hmod x.val y.val y.isLt, Bool.and_eq_true] at hstep
        exact cpdlSameUniv_trans fl u x.val y.val ihs
          (ih α (by omega) hα x.val y.val x.isLt y.isLt hstep.2).2.2

private theorem cpdlSatDecide_sound (φ : CPDLFormula) :
    cpdlSatDecide (φ, 2 ^ φ.tokens.length) = true → φ ∈ CPDLSat := by
  set M := 2 ^ φ.tokens.length
  set fl := cpdlFLTokens φ
  set progs := cpdlProgTokens φ
  set init := (List.range M).map (cpdlLocalOk fl)
  set final := (cpdlElimStep fl progs M)^[M] init
  have hspec := cpdlFLTokens_spec φ
  have hMpos : 0 < M := Nat.two_pow_pos φ.tokens.length
  have hfix : cpdlElimStep fl progs M final = final :=
    cpdlElimStep_fixpoint fl progs M init (by simp [init])
  have hfinal_init : ∀ u < M, final.getD u false = true → cpdlLocalOk fl u = true := by
    have hmon : ∀ k u, ((cpdlElimStep fl progs M)^[k] init).getD u false = true →
        init.getD u false = true := by
      intro k
      induction k with
      | zero => intro _ h; exact h
      | succ k ih =>
        intro u h; rw [Function.iterate_succ_apply'] at h
        exact ih u (cpdlElimStep_mono fl progs M _ u h)
    intro u hu hf
    have hi := hmon M u hf
    rw [getD_map_range M (cpdlLocalOk fl) u false hu] at hi
    exact hi
  have hidx_lt : ∀ x y, x < M → y < M → x * M + y < M * M := fun _ _ => cpdl_idx_lt
  have hdiv : ∀ x y, y < M → (x * M + y) / M = x := fun _ _ => cpdl_idx_div hMpos
  have hmod : ∀ x y, y < M → (x * M + y) % M = y := fun _ _ => cpdl_idx_mod
  intro hdec
  simp only [cpdlSatDecide_def] at hdec
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true] at hdec
  rcases hdec with ⟨u₀, hu₀, hfin0, hbit0⟩
  let W := { u : Fin M // final.getD u.val false = true ∧ cpdlSameUniv fl u.val u₀ = true }
  let N : CPDLModel W :=
    { R := fun a => { p | cpdlEdgeOk fl a p.1.val.val p.2.val.val = true }
      V := fun p => { x | x.val.val.testBit (fl.idxOf (CPDLFormula.atom p).tokens) = true } }
  have hmain : ∀ s,
      (∀ θ : CPDLFormula, cpdlSizeF θ ≤ s → θ.tokens ∈ fl →
        ∀ x : W, CPDLModels N x θ ↔ x.val.val.testBit (fl.idxOf θ.tokens) = true) ∧
      (∀ π : CPDLProgram, cpdlSizeP π ≤ s →
        (∀ ψ : CPDLFormula, (CPDLFormula.box π ψ).tokens ∈ fl →
          ∀ x y : W, CPDLRel N π x y →
            x.val.val.testBit (fl.idxOf (CPDLFormula.box π ψ).tokens) = true →
            y.val.val.testBit (fl.idxOf ψ.tokens) = true) ∧
        (π.tokens ∈ progs →
          ∀ x y : W,
            ((evalAllProgs fl progs M final).getD (progs.idxOf π.tokens) []).getD
              (x.val.val * M + y.val.val) false = true →
            CPDLRel N π x y)) := by
    intro s
    induction s with
    | zero =>
      refine ⟨fun θ h => by cases θ <;> simp [cpdlSizeF] at h,
              fun π h => by cases π <;> simp [cpdlSizeP] at h⟩
    | succ s ih =>
      have hget_fl : ∀ {θ : CPDLFormula}, θ.tokens ∈ fl →
          fl.getD (fl.idxOf θ.tokens) [] = θ.tokens := by
        intro θ hθ
        have hlt := List.idxOf_lt_length_iff.mpr hθ
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
          List.getElem_idxOf hlt]
      have hloc : ∀ (x : W) {θ : CPDLFormula}, θ.tokens ∈ fl →
          (match θ.tokens with
          | (.neg, _) :: rest =>
            x.val.val.testBit (fl.idxOf θ.tokens) == !(x.val.val.testBit (fl.idxOf rest))
          | (.imp, _) :: rest =>
            let l1 := (cpdlLens θ.tokens).getD 1 1
            x.val.val.testBit (fl.idxOf θ.tokens) ==
              (!(x.val.val.testBit (fl.idxOf (rest.take l1))) ||
                x.val.val.testBit (fl.idxOf (rest.drop l1)))
          | (.box, _) :: rest =>
            let lp := (cpdlLens θ.tokens).getD 1 1
            let ptoks := rest.take lp
            let ftoks := rest.drop lp
            let plens := cpdlLens ptoks
            match ptoks with
            | (.univ, _) :: _ =>
              !(x.val.val.testBit (fl.idxOf θ.tokens)) || x.val.val.testBit (fl.idxOf ftoks)
            | (.test, _) :: prest =>
              x.val.val.testBit (fl.idxOf θ.tokens) ==
                (!(x.val.val.testBit (fl.idxOf prest)) || x.val.val.testBit (fl.idxOf ftoks))
            | (.cup, _) :: prest =>
              let l1 := plens.getD 1 1
              x.val.val.testBit (fl.idxOf θ.tokens) ==
                (x.val.val.testBit (fl.idxOf ((.box, 0) :: (prest.take l1 ++ ftoks))) &&
                  x.val.val.testBit (fl.idxOf ((.box, 0) :: (prest.drop l1 ++ ftoks))))
            | (.seq, _) :: prest =>
              let l1 := plens.getD 1 1
              let f2 := (.box, 0) :: (prest.drop l1 ++ ftoks)
              x.val.val.testBit (fl.idxOf θ.tokens) ==
                x.val.val.testBit (fl.idxOf ((.box, 0) :: (prest.take l1 ++ f2)))
            | (.star, _) :: prest =>
              x.val.val.testBit (fl.idxOf θ.tokens) ==
                (x.val.val.testBit (fl.idxOf ftoks) &&
                  x.val.val.testBit (fl.idxOf ((.box, 0) :: (prest ++ θ.tokens))))
            | _ => true
          | _ => true) = true := by
        intro x θ hθ
        have hl := hfinal_init x.val.val x.val.isLt x.property.1
        rw [cpdlLocalOk_def] at hl
        rw [List.all_eq_true] at hl
        have hhi := hl (fl.idxOf θ.tokens) (List.mem_range.mpr (List.idxOf_lt_length_iff.mpr hθ))
        dsimp only at hhi
        rw [hget_fl hθ] at hhi
        exact hhi
      have htake_get : ∀ {p : List CPDLToken} {α : CPDLProgram},
          progs.idxOf α.tokens < progs.idxOf p →
          ((evalAllProgs fl progs M final).take (progs.idxOf p)).getD (progs.idxOf α.tokens) [] =
          (evalAllProgs fl progs M final).getD (progs.idxOf α.tokens) [] := by
        intro p α hlt
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hlt]
      have hprog_part : ∀ π : CPDLProgram, cpdlSizeP π ≤ s + 1 →
          (∀ ψ : CPDLFormula, (CPDLFormula.box π ψ).tokens ∈ fl →
            ∀ x y : W, CPDLRel N π x y →
              x.val.val.testBit (fl.idxOf (CPDLFormula.box π ψ).tokens) = true →
              y.val.val.testBit (fl.idxOf ψ.tokens) = true) ∧
          (π.tokens ∈ progs →
            ∀ x y : W,
              ((evalAllProgs fl progs M final).getD (progs.idxOf π.tokens) []).getD
                (x.val.val * M + y.val.val) false = true →
              CPDLRel N π x y) := by
        intro π hsz
        cases π with
        | act a =>
          constructor
          · intro ψ hmem x y hrel hbx
            change cpdlEdgeOk fl a x.val.val y.val.val = true at hrel
            simp only [cpdlEdgeOk_def] at hrel
            simp only [Bool.and_eq_true, List.all_eq_true] at hrel
            have hi := hrel.2 (fl.idxOf (CPDLFormula.box (.act a) ψ).tokens)
              (List.mem_range.mpr (List.idxOf_lt_length_iff.mpr hmem))
            rw [hget_fl hmem] at hi
            simp only [CPDLFormula.tokens, CPDLProgram.tokens, List.cons_append, List.nil_append]
              at hi hbx
            simp only [beq_self_eq_true, ↓reduceIte, hbx, Bool.not_true, Bool.false_or] at hi
            exact hi
          · intro hπ x y hmat
            rw [heval_mat_aux fl progs M final (.act a) hπ] at hmat
            have hidx := hidx_lt x.val.val y.val.val x.val.isLt y.val.isLt
            simp only [CPDLProgram.tokens, evalOneProg_act,
              getD_map_range (M * M) _ _ false hidx, hdiv x.val.val y.val.val y.val.isLt,
              hmod x.val.val y.val.val y.val.isLt, Bool.and_eq_true] at hmat
            exact hmat.2
        | univ =>
          constructor
          · intro ψ hmem x y _ hbx
            have hsu : cpdlSameUniv fl x.val.val y.val.val = true :=
              cpdlSameUniv_trans fl x.val.val u₀ y.val.val x.property.2
                (cpdlSameUniv_symm fl y.val.val u₀ y.property.2)
            simp only [cpdlSameUniv_def] at hsu
            rw [List.all_eq_true] at hsu
            have hsame := hsu (fl.idxOf (CPDLFormula.box .univ ψ).tokens)
              (List.mem_range.mpr (List.idxOf_lt_length_iff.mpr hmem))
            rw [hget_fl hmem] at hsame
            simp only [CPDLFormula.tokens, CPDLProgram.tokens, List.cons_append, List.nil_append,
              beq_iff_eq] at hsame hbx
            have hby : y.val.val.testBit (fl.idxOf ((.box, 0) :: (.univ, 0) :: ψ.tokens)) = true :=
              by rw [← hsame]; exact hbx
            have hly := hloc y hmem
            have hlp : (cpdlLens ((.box, 0) :: ((.univ : CPDLProgram).tokens ++ ψ.tokens))).getD
                1 1 = (CPDLProgram.univ).tokens.length := by
              simpa [CPDLFormula.tokens] using cpdlLens_getD_prog
                (show (CPDLFormula.box .univ ψ).tokens =
                  [(.box, 0)] ++ (.univ : CPDLProgram).tokens ++ ψ.tokens by
                    simp [CPDLFormula.tokens])
            simp only [CPDLFormula.tokens] at hly
            simp only [hlp, List.take_left, List.drop_left] at hly
            simp only [CPDLProgram.tokens, List.cons_append, List.nil_append,
              hby, Bool.not_true, Bool.false_or] at hly
            exact hly
          · intro _ _ _ _; trivial
        | test χ =>
          have hχsz : cpdlSizeF χ ≤ s := by simp [cpdlSizeP] at hsz; omega
          constructor
          · intro ψ hmem x y ⟨hxy, hmodχ⟩ hbx
            subst hxy
            have hχfl : χ.tokens ∈ fl :=
              hspec.2.2.2.2 _ hmem χ.tokens (by rw [flExpandTok_formula]; simp)
            have hbχ : x.val.val.testBit (fl.idxOf χ.tokens) = true :=
              (ih.1 χ hχsz hχfl x).mp hmodχ
            have hlx := hloc x hmem
            have hlp : (cpdlLens ((.box, 0) :: ((CPDLProgram.test χ).tokens ++ ψ.tokens))).getD
                1 1 = (CPDLProgram.test χ).tokens.length := by
              simpa [CPDLFormula.tokens] using cpdlLens_getD_prog
                (show (CPDLFormula.box (.test χ) ψ).tokens =
                  [(.box, 0)] ++ (CPDLProgram.test χ).tokens ++ ψ.tokens by
                    simp [CPDLFormula.tokens])
            simp only [CPDLFormula.tokens] at hlx hbx
            simp only [hlp, List.take_left, List.drop_left] at hlx
            simp only [CPDLProgram.tokens, List.cons_append] at hlx hbx
            simp only [hbx, hbχ, Bool.not_true, Bool.false_or, beq_iff_eq] at hlx
            exact hlx.symm
          · intro hπ x y hmat
            rw [heval_mat_aux fl progs M final (.test χ) hπ] at hmat
            have hidx := hidx_lt x.val.val y.val.val x.val.isLt y.val.isLt
            simp only [CPDLProgram.tokens, evalOneProg_test,
              getD_map_range (M * M) _ _ false hidx, hdiv x.val.val y.val.val y.val.isLt,
              hmod x.val.val y.val.val y.val.isLt, Bool.and_eq_true, beq_iff_eq] at hmat
            rcases hmat with ⟨⟨_, hxy⟩, hbχ⟩
            have hχfl : χ.tokens ∈ fl := test_mem_cpdlFLTokens φ hπ
            refine ⟨Subtype.ext (Fin.ext hxy), (ih.1 χ hχsz hχfl x).mpr hbχ⟩
        | cup α β =>
          simp only [cpdlSizeP] at hsz
          have ihα := ih.2 α (by omega)
          have ihβ := ih.2 β (by omega)
          constructor
          · intro ψ hmem x y hrel hbx
            have hlx := hloc x hmem
            have hlp : (cpdlLens ((.box, 0) :: ((CPDLProgram.cup α β).tokens ++ ψ.tokens))).getD
                1 1 = (CPDLProgram.cup α β).tokens.length := by
              simpa [CPDLFormula.tokens] using cpdlLens_getD_prog
                (show (CPDLFormula.box (.cup α β) ψ).tokens =
                  [(.box, 0)] ++ (CPDLProgram.cup α β).tokens ++ ψ.tokens by
                    simp [CPDLFormula.tokens])
            have hl1 : (cpdlLens ((.cup, 0) :: (α.tokens ++ β.tokens))).getD 1 1 =
                α.tokens.length := by
              simpa [CPDLProgram.tokens] using cpdlLens_getD_prog
                (show (CPDLProgram.cup α β).tokens = [(.cup, 0)] ++ α.tokens ++ β.tokens by
                  simp [CPDLProgram.tokens])
            simp only [CPDLFormula.tokens] at hlx hbx
            simp only [hlp, List.take_left, List.drop_left] at hlx
            simp only [CPDLProgram.tokens, hl1, List.take_left, List.drop_left,
              List.cons_append, List.append_assoc] at hlx hbx
            rw [hbx, beq_iff_eq] at hlx
            have hlx' := Bool.and_eq_true _ _ |>.mp hlx.symm
            have h1 := hspec.2.2.2.2 _ hmem (CPDLFormula.box α ψ).tokens
              (by rw [flExpandTok_formula]; simp)
            have h2 := hspec.2.2.2.2 _ hmem (CPDLFormula.box β ψ).tokens
              (by rw [flExpandTok_formula]; simp)
            rcases hrel with hrα | hrβ
            · exact ihα.1 ψ h1 x y hrα (by simpa [CPDLFormula.tokens] using hlx'.1)
            · exact ihβ.1 ψ h2 x y hrβ (by simpa [CPDLFormula.tokens] using hlx'.2)
          · intro hπ x y hmat
            rw [heval_mat_aux fl progs M final (.cup α β) hπ] at hmat
            have hlt1 : progs.idxOf α.tokens < progs.idxOf ((.cup, 0) :: (α.tokens ++ β.tokens)) :=
              (subprog_idxOf_lt φ hπ).1
            have hlt2 : progs.idxOf β.tokens < progs.idxOf ((.cup, 0) :: (α.tokens ++ β.tokens)) :=
              (subprog_idxOf_lt φ hπ).2
            have hα : α.tokens ∈ progs :=
              List.idxOf_lt_length_iff.mp (lt_trans hlt1 (List.idxOf_lt_length_iff.mpr hπ))
            have hβ : β.tokens ∈ progs :=
              List.idxOf_lt_length_iff.mp (lt_trans hlt2 (List.idxOf_lt_length_iff.mpr hπ))
            have hl1 : (cpdlLens ((.cup, 0) :: (α.tokens ++ β.tokens))).getD 1 1 =
                α.tokens.length := by
              simpa [CPDLProgram.tokens] using cpdlLens_getD_prog
                (show (CPDLProgram.cup α β).tokens = [(.cup, 0)] ++ α.tokens ++ β.tokens by
                  simp [CPDLProgram.tokens])
            have hidx := hidx_lt x.val.val y.val.val x.val.isLt y.val.isLt
            simp only [CPDLProgram.tokens, evalOneProg_cup, hl1, List.take_left, List.drop_left,
              htake_get hlt1, htake_get hlt2, getD_map_range (M * M) _ _ false hidx,
              Bool.or_eq_true] at hmat
            rcases hmat with h1 | h2
            · exact Or.inl (ihα.2 hα x y h1)
            · exact Or.inr (ihβ.2 hβ x y h2)
        | seq α β =>
          simp only [cpdlSizeP] at hsz
          have ihα := ih.2 α (by omega)
          have ihβ := ih.2 β (by omega)
          constructor
          · intro ψ hmem x y ⟨z, hxz, hzy⟩ hbx
            have hlx := hloc x hmem
            have hlp : (cpdlLens ((.box, 0) :: ((CPDLProgram.seq α β).tokens ++ ψ.tokens))).getD
                1 1 = (CPDLProgram.seq α β).tokens.length := by
              simpa [CPDLFormula.tokens] using cpdlLens_getD_prog
                (show (CPDLFormula.box (.seq α β) ψ).tokens =
                  [(.box, 0)] ++ (CPDLProgram.seq α β).tokens ++ ψ.tokens by
                    simp [CPDLFormula.tokens])
            have hl1 : (cpdlLens ((.seq, 0) :: (α.tokens ++ β.tokens))).getD 1 1 =
                α.tokens.length := by
              simpa [CPDLProgram.tokens] using cpdlLens_getD_prog
                (show (CPDLProgram.seq α β).tokens = [(.seq, 0)] ++ α.tokens ++ β.tokens by
                  simp [CPDLProgram.tokens])
            simp only [CPDLFormula.tokens] at hlx hbx
            simp only [hlp, List.take_left, List.drop_left] at hlx
            simp only [CPDLProgram.tokens, hl1, List.take_left, List.drop_left,
              List.cons_append, List.append_assoc] at hlx hbx
            rw [hbx, beq_iff_eq] at hlx
            have h1 := hspec.2.2.2.2 _ hmem (CPDLFormula.box α (.box β ψ)).tokens
              (by rw [flExpandTok_formula]; simp)
            have h2 := hspec.2.2.2.2 _ hmem (CPDLFormula.box β ψ).tokens
              (by rw [flExpandTok_formula]; simp)
            have hbz := ihα.1 (.box β ψ) h1 x z hxz
              (by simpa [CPDLFormula.tokens] using hlx.symm)
            exact ihβ.1 ψ h2 z y hzy hbz
          · intro hπ x y hmat
            rw [heval_mat_aux fl progs M final (.seq α β) hπ] at hmat
            obtain ⟨hlt1, hlt2, hα, hβ, hl1⟩ := cpdl_seq_subprog_lt φ hπ
            have hidx := hidx_lt x.val.val y.val.val x.val.isLt y.val.isLt
            simp only [CPDLProgram.tokens, evalOneProg_seq, hl1, List.take_left, List.drop_left,
              htake_get hlt1, htake_get hlt2, getD_map_range (M * M) _ _ false hidx,
              hdiv x.val.val y.val.val y.val.isLt, hmod x.val.val y.val.val y.val.isLt,
              List.any_eq_true, List.mem_range, Bool.and_eq_true] at hmat
            rcases hmat with ⟨w, hw, h1, h2⟩
            have hinv1 := evalAllProgs_inv φ final α.tokens.length α le_rfl hα x.val.val w
              x.val.isLt hw h1
            let z : W := ⟨⟨w, hw⟩, hinv1.2.1,
              cpdlSameUniv_trans fl w x.val.val u₀
                (cpdlSameUniv_symm fl x.val.val w hinv1.2.2) x.property.2⟩
            exact ⟨z, ihα.2 hα x z h1, ihβ.2 hβ z y h2⟩
        | star α =>
          simp only [cpdlSizeP] at hsz
          have ihα := ih.2 α (by omega)
          constructor
          · intro ψ hmem x y hrt hbx
            have hstar_step : ∀ z : W,
                z.val.val.testBit (fl.idxOf (CPDLFormula.box (.star α) ψ).tokens) = true →
                  z.val.val.testBit (fl.idxOf ψ.tokens) = true ∧
                  z.val.val.testBit (fl.idxOf (CPDLFormula.box α (.box (.star α) ψ)).tokens) =
                    true := by
              intro z hbz
              have hlz := hloc z hmem
              have hlp : (cpdlLens ((.box, 0) :: ((CPDLProgram.star α).tokens ++ ψ.tokens))).getD
                  1 1 = (CPDLProgram.star α).tokens.length := by
                simpa [CPDLFormula.tokens] using cpdlLens_getD_prog
                  (show (CPDLFormula.box (.star α) ψ).tokens =
                    [(.box, 0)] ++ (CPDLProgram.star α).tokens ++ ψ.tokens by
                      simp [CPDLFormula.tokens])
              simp only [CPDLFormula.tokens] at hlz hbz
              simp only [hlp, List.take_left, List.drop_left] at hlz
              simp only [CPDLProgram.tokens, List.cons_append] at hlz hbz
              rw [hbz, beq_iff_eq] at hlz
              have hlz' := Bool.and_eq_true _ _ |>.mp hlz.symm
              simpa [CPDLFormula.tokens, CPDLProgram.tokens, List.cons_append] using hlz'
            have h1 := hspec.2.2.2.2 _ hmem (CPDLFormula.box α (.box (.star α) ψ)).tokens
              (by rw [flExpandTok_formula]; simp)
            have hpres : y.val.val.testBit (fl.idxOf (CPDLFormula.box (.star α) ψ).tokens) =
                true := by
              induction hrt with
              | refl => exact hbx
              | tail _ hstep ihs => exact ihα.1 _ h1 _ _ hstep (hstar_step _ ihs).2
            exact (hstar_step y hpres).1
          · intro hπ x y hmat
            rw [heval_mat_aux fl progs M final (.star α) hπ] at hmat
            have hlt1 : progs.idxOf α.tokens < progs.idxOf ((.star, 0) :: α.tokens) :=
              subprog_idxOf_lt_general φ hπ 1 (by omega)
                ⟨[(.star, 0)], [], rfl, by simp [CPDLProgram.tokens]⟩
            have hα : α.tokens ∈ progs :=
              List.idxOf_lt_length_iff.mp (lt_trans hlt1 (List.idxOf_lt_length_iff.mpr hπ))
            have hidx := hidx_lt x.val.val y.val.val x.val.isLt y.val.isLt
            simp only [CPDLProgram.tokens, evalOneProg_star, htake_get hlt1,
              getD_map_range (M * M) _ _ false hidx, hdiv x.val.val y.val.val y.val.isLt,
              hmod x.val.val y.val.val y.val.isLt, Bool.and_eq_true] at hmat
            rw [warshallReflTrans_iff M _ x.val.isLt y.val.isLt] at hmat
            have hreach : ∀ (a b : Fin M),
                Relation.ReflTransGen
                  (fun p q : Fin M => ((List.range (M * M)).map fun idx =>
                    final.getD (idx / M) false && final.getD (idx % M) false &&
                      ((evalAllProgs fl progs M final).getD (progs.idxOf α.tokens)
                        []).getD idx false).getD
                    (p.val * M + q.val) false = true) a b →
                ∀ (ha : final.getD a.val false = true ∧ cpdlSameUniv fl a.val u₀ = true)
                  (hb : final.getD b.val false = true ∧ cpdlSameUniv fl b.val u₀ = true),
                  Relation.ReflTransGen (CPDLRel N α) ⟨a, ha⟩ ⟨b, hb⟩ := by
              intro a b hrt
              induction hrt with
              | refl => intro _ _; exact Relation.ReflTransGen.refl
              | @tail p q _ hstep ihs =>
                intro ha hq
                have hpq := hidx_lt p.val q.val p.isLt q.isLt
                simp only [getD_map_range (M * M) _ _ false hpq, hdiv p.val q.val q.isLt,
                  hmod p.val q.val q.isLt, Bool.and_eq_true] at hstep
                have hinvp := evalAllProgs_inv φ final α.tokens.length α le_rfl hα p.val q.val
                  p.isLt q.isLt hstep.2
                have hp : final.getD p.val false = true ∧ cpdlSameUniv fl p.val u₀ = true :=
                  ⟨hinvp.1, cpdlSameUniv_trans fl p.val q.val u₀ hinvp.2.2 hq.2⟩
                exact Relation.ReflTransGen.tail (ihs ha hp) (ihα.2 hα ⟨p, hp⟩ ⟨q, hq⟩ hstep.2)
            exact hreach x.val y.val hmat.2 x.property y.property
      refine ⟨?_, hprog_part⟩
      intro θ hsz hθ x
      cases θ with
      | atom p => rfl
      | neg ψ =>
        simp only [cpdlSizeF] at hsz
        have hψfl : ψ.tokens ∈ fl :=
          hspec.2.2.2.2 _ hθ ψ.tokens (by rw [flExpandTok_formula]; simp)
        have hlx := hloc x hθ
        simp only [CPDLFormula.tokens, beq_iff_eq] at hlx
        simp only [CPDLModels, ih.1 ψ (by omega) hψfl x, CPDLFormula.tokens, hlx,
          Bool.not_eq_true', Bool.eq_false_iff]
      | imp ψ χ =>
        simp only [cpdlSizeF] at hsz
        have hψfl : ψ.tokens ∈ fl :=
          hspec.2.2.2.2 _ hθ ψ.tokens (by rw [flExpandTok_formula]; simp)
        have hχfl : χ.tokens ∈ fl :=
          hspec.2.2.2.2 _ hθ χ.tokens (by rw [flExpandTok_formula]; simp)
        have hlx := hloc x hθ
        have hl1 : (cpdlLens ((.imp, 0) :: (ψ.tokens ++ χ.tokens))).getD 1 1 =
            ψ.tokens.length := by
          simpa [CPDLFormula.tokens] using cpdlLens_getD_formula
            (show (CPDLFormula.imp ψ χ).tokens = [(.imp, 0)] ++ ψ.tokens ++ χ.tokens by
              simp [CPDLFormula.tokens])
        simp only [CPDLFormula.tokens] at hlx
        simp only [hl1, List.take_left, List.drop_left, beq_iff_eq] at hlx
        simp only [CPDLModels, ih.1 ψ (by omega) hψfl x, ih.1 χ (by omega) hχfl x,
          CPDLFormula.tokens, hlx, Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff]
        tauto
      | box π ψ =>
        simp only [cpdlSizeF] at hsz
        have hψfl : ψ.tokens ∈ fl := by
          cases π <;> exact hspec.2.2.2.2 _ hθ ψ.tokens (by rw [flExpandTok_formula]; simp)
        constructor
        · intro hmod
          by_contra hfalse
          have hbf : x.val.val.testBit (fl.idxOf (CPDLFormula.box π ψ).tokens) = false :=
            Bool.eq_false_iff.mpr hfalse
          have helim : (cpdlElimStep fl progs M final).getD x.val.val false = true := by
            rw [hfix]; exact x.property.1
          rw [cpdlElimStep_def] at helim
          simp only [getD_map_range M _ _ false x.val.isLt, Bool.and_eq_true,
            List.all_eq_true] at helim
          have hwit := helim.2 (fl.idxOf (CPDLFormula.box π ψ).tokens)
            (List.mem_range.mpr (List.idxOf_lt_length_iff.mpr hθ))
          rw [hbf, hget_fl hθ] at hwit
          have hlp : (cpdlLens ((.box, 0) :: (π.tokens ++ ψ.tokens))).getD 1 1 =
              π.tokens.length := by
            simpa [CPDLFormula.tokens] using cpdlLens_getD_prog
              (show (CPDLFormula.box π ψ).tokens = [(.box, 0)] ++ π.tokens ++ ψ.tokens by
                simp [CPDLFormula.tokens])
          simp only [Bool.false_eq_true, ↓reduceIte, CPDLFormula.tokens] at hwit
          simp only [hlp, List.take_left, List.drop_left] at hwit
          cases π with
          | act a =>
            simp only [CPDLProgram.tokens, List.any_eq_true, List.mem_range,
              Bool.and_eq_true, Bool.not_eq_true'] at hwit
            rcases hwit with ⟨v, hv, ⟨hvf, hedge⟩, hbv⟩
            have hsu : cpdlSameUniv fl v u₀ = true := by
              have h1 : cpdlSameUniv fl x.val.val v = true := by
                simp only [cpdlEdgeOk_def] at hedge; exact (Bool.and_eq_true ..).mp hedge |>.1
              exact cpdlSameUniv_trans fl v x.val.val u₀
                (cpdlSameUniv_symm fl x.val.val v h1) x.property.2
            let y : W := ⟨⟨v, hv⟩, hvf, hsu⟩
            have htrue := (ih.1 ψ (by omega) hψfl y).mp (hmod y hedge)
            exact Bool.false_ne_true (hbv.symm.trans htrue)
          | univ =>
            simp only [CPDLProgram.tokens, List.any_eq_true, List.mem_range,
              Bool.and_eq_true, Bool.not_eq_true'] at hwit
            rcases hwit with ⟨v, hv, ⟨hvf, hsu1⟩, hbv⟩
            let y : W := ⟨⟨v, hv⟩, hvf, cpdlSameUniv_trans fl v x.val.val u₀
              (cpdlSameUniv_symm fl x.val.val v hsu1) x.property.2⟩
            have htrue := (ih.1 ψ (by omega) hψfl y).mp (hmod y trivial)
            exact Bool.false_ne_true (hbv.symm.trans htrue)
          | test χ =>
            have hlx := hloc x hθ
            simp only [CPDLFormula.tokens] at hlx hbf
            simp only [hlp, List.take_left, List.drop_left] at hlx
            simp only [CPDLProgram.tokens, List.cons_append] at hlx hbf
            rw [hbf, beq_iff_eq] at hlx
            have hnot_or : (!(x.val.val.testBit (fl.idxOf χ.tokens)) ||
                x.val.val.testBit (fl.idxOf ψ.tokens)) = false := hlx.symm
            simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hnot_or
            have hχfl : χ.tokens ∈ fl :=
              hspec.2.2.2.2 _ hθ χ.tokens (by rw [flExpandTok_formula]; simp)
            have hχm : CPDLModels N x χ :=
              (ih.1 χ (by simp [cpdlSizeP] at hsz; omega) hχfl x).mpr hnot_or.1
            have htrue := (ih.1 ψ (by omega) hψfl x).mp (hmod x ⟨rfl, hχm⟩)
            exact Bool.false_ne_true (hnot_or.2.symm.trans htrue)
          | cup α β =>
            have hlx := hloc x hθ
            have hl1 : (cpdlLens ((.cup, 0) :: (α.tokens ++ β.tokens))).getD 1 1 =
                α.tokens.length := by
              simpa [CPDLProgram.tokens] using cpdlLens_getD_prog
                (show (CPDLProgram.cup α β).tokens = [(.cup, 0)] ++ α.tokens ++ β.tokens by
                  simp [CPDLProgram.tokens])
            simp only [CPDLFormula.tokens] at hlx hbf
            simp only [hlp, List.take_left, List.drop_left] at hlx
            simp only [CPDLProgram.tokens, hl1, List.take_left, List.drop_left,
              List.cons_append, List.append_assoc] at hlx hbf
            rw [hbf, beq_iff_eq] at hlx
            have hfalse_and : (x.val.val.testBit (fl.idxOf (CPDLFormula.box α ψ).tokens) &&
                x.val.val.testBit (fl.idxOf (CPDLFormula.box β ψ).tokens)) = false := by
              simpa [CPDLFormula.tokens] using hlx.symm
            simp only [Bool.and_eq_false_iff] at hfalse_and
            have h1 := hspec.2.2.2.2 _ hθ (CPDLFormula.box α ψ).tokens
              (by rw [flExpandTok_formula]; simp)
            have h2 := hspec.2.2.2.2 _ hθ (CPDLFormula.box β ψ).tokens
              (by rw [flExpandTok_formula]; simp)
            simp only [cpdlSizeP] at hsz
            rcases hfalse_and with hf1 | hf2
            · have htrue := (ih.1 (.box α ψ) (by simp [cpdlSizeF]; omega) h1 x).mp
                (fun y hr => hmod y (Or.inl hr))
              exact Bool.false_ne_true (hf1.symm.trans htrue)
            · have htrue := (ih.1 (.box β ψ) (by simp [cpdlSizeF]; omega) h2 x).mp
                (fun y hr => hmod y (Or.inr hr))
              exact Bool.false_ne_true (hf2.symm.trans htrue)
          | seq α β =>
            have hlx := hloc x hθ
            have hl1 : (cpdlLens ((.seq, 0) :: (α.tokens ++ β.tokens))).getD 1 1 =
                α.tokens.length := by
              simpa [CPDLProgram.tokens] using cpdlLens_getD_prog
                (show (CPDLProgram.seq α β).tokens = [(.seq, 0)] ++ α.tokens ++ β.tokens by
                  simp [CPDLProgram.tokens])
            simp only [CPDLFormula.tokens] at hlx hbf
            simp only [hlp, List.take_left, List.drop_left] at hlx
            simp only [CPDLProgram.tokens, hl1, List.take_left, List.drop_left,
              List.cons_append, List.append_assoc] at hlx hbf
            rw [hbf, beq_iff_eq] at hlx
            have hf1 : x.val.val.testBit (fl.idxOf (CPDLFormula.box α (.box β ψ)).tokens) =
                false := by
              simpa [CPDLFormula.tokens] using hlx.symm
            have h1 := hspec.2.2.2.2 _ hθ (CPDLFormula.box α (.box β ψ)).tokens
              (by rw [flExpandTok_formula]; simp)
            simp only [cpdlSizeP] at hsz
            have htrue := (ih.1 (.box α (.box β ψ)) (by simp [cpdlSizeF]; omega) h1 x).mp
              (fun z hxz y hzy => hmod y ⟨z, hxz, hzy⟩)
            exact Bool.false_ne_true (hf1.symm.trans htrue)
          | star α =>
            simp only [CPDLProgram.tokens, List.any_eq_true, List.mem_range,
              Bool.and_eq_true, Bool.not_eq_true'] at hwit
            rcases hwit with ⟨v, hv, ⟨hvf, hmat⟩, hbv⟩
            have hπ : (CPDLProgram.star α).tokens ∈ progs := prog_mem_cpdlProgTokens hθ
            have hinv_s := evalAllProgs_inv φ final (CPDLProgram.star α).tokens.length (.star α)
              le_rfl hπ x.val.val v x.val.isLt hv hmat
            let y : W := ⟨⟨v, hv⟩, hvf, cpdlSameUniv_trans fl v x.val.val u₀
              (cpdlSameUniv_symm fl x.val.val v hinv_s.2.2) x.property.2⟩
            have hrel : CPDLRel N (.star α) x y :=
              (hprog_part (.star α) (by omega)).2 hπ x y hmat
            have htrue := (ih.1 ψ (by omega) hψfl y).mp (hmod y hrel)
            exact Bool.false_ne_true (hbv.symm.trans htrue)
        · intro hbx y hrel
          exact (ih.1 ψ (by omega) hψfl y).mpr
            ((hprog_part π (by omega)).1 ψ hθ x y hrel hbx)
  let x₀ : W := ⟨⟨u₀, hu₀⟩, hfin0, cpdlSameUniv_refl fl u₀⟩
  exact ⟨W, N, x₀, (hmain (cpdlSizeF φ)).1 φ le_rfl hspec.1 x₀ |>.mpr hbit0⟩

private theorem cpdlSatDecide_complete (φ : CPDLFormula) :
    φ ∈ CPDLSat → cpdlSatDecide (φ, 2 ^ φ.tokens.length) = true := by
  set M := 2 ^ φ.tokens.length
  set fl := cpdlFLTokens φ
  set progs := cpdlProgTokens φ
  set init := (List.range M).map (cpdlLocalOk fl)
  have hspec := cpdlFLTokens_spec φ
  have hfl_len : fl.length ≤ φ.tokens.length := hspec.2.2.2.1
  have hMpos : 0 < M := Nat.two_pow_pos φ.tokens.length
  have hidx_lt : ∀ x y, x < M → y < M → x * M + y < M * M := fun _ _ => cpdl_idx_lt
  have hdiv : ∀ x y, y < M → (x * M + y) / M = x := fun _ _ => cpdl_idx_div hMpos
  have hmod : ∀ x y, y < M → (x * M + y) % M = y := fun _ _ => cpdl_idx_mod
  rintro ⟨W, N, w₀, hmod0⟩
  classical
  let flForm (i : ℕ) : CPDLFormula :=
    if h : i < fl.length then (hspec.2.2.1 (fl[i]'h) (List.getElem_mem h)).choose
    else .atom 0
  have hflForm_tok : ∀ i (hi : i < fl.length), (flForm i).tokens = fl[i]'hi := fun i hi => by
    simp only [flForm, hi, ↓reduceDIte]
    exact (hspec.2.2.1 (fl[i]'hi) (List.getElem_mem hi)).choose_spec.2
  let worldType (w : W) : ℕ :=
    (List.range fl.length).foldl
      (fun acc i => if CPDLModels N w (flForm i) then acc ||| (1 <<< i) else acc) 0
  have hwt_spec : ∀ w : W, worldType w < M ∧
      ∀ i (hi : i < fl.length), (worldType w).testBit i = true ↔ CPDLModels N w (flForm i) := by
    intro w
    unfold worldType
    suffices h : ∀ k ≤ fl.length,
        ((List.range k).foldl
          (fun acc i => if CPDLModels N w (flForm i) then acc ||| (1 <<< i) else acc) 0) < M ∧
        ∀ i < fl.length,
          ((List.range k).foldl
            (fun acc i => if CPDLModels N w (flForm i) then acc ||| (1 <<< i) else acc) 0).testBit
              i = true ↔ i < k ∧ CPDLModels N w (flForm i) by
      have h0 := h fl.length le_rfl
      exact ⟨h0.1, fun i hi => by simpa [hi] using h0.2 i hi⟩
    intro k
    induction k with
    | zero => intro _; exact ⟨hMpos, fun _ _ => by simp⟩
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set acc := (List.range k).foldl
        (fun acc i => if CPDLModels N w (flForm i) then acc ||| (1 <<< i) else acc) 0
      have hrec := ih (by omega)
      have hpow : (1 <<< k) < M := by
        rw [Nat.shiftLeft_eq, one_mul]
        exact Nat.pow_lt_pow_right (by omega) (by omega)
      split_ifs with hmk
      · refine ⟨Nat.or_lt_two_pow hrec.1 hpow, fun i hi => ?_⟩
        rw [Nat.testBit_or, Bool.or_eq_true, hrec.2 i hi, Nat.shiftLeft_eq, one_mul,
          Nat.testBit_two_pow, decide_eq_true_iff]
        constructor
        · rintro (⟨h1, h2⟩ | rfl)
          · exact ⟨by omega, h2⟩
          · exact ⟨by omega, hmk⟩
        · rintro ⟨h1, h2⟩
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h1) with hlt | rfl
          · exact Or.inl ⟨hlt, h2⟩
          · exact Or.inr rfl
      · refine ⟨hrec.1, fun i hi => ?_⟩
        rw [hrec.2 i hi]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
        · rintro ⟨h1, h2⟩
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h1) with hlt | rfl
          · exact ⟨hlt, h2⟩
          · exact absurd h2 hmk
  have hwt_bit : ∀ (w : W) {θ : CPDLFormula}, θ.tokens ∈ fl →
      ((worldType w).testBit (fl.idxOf θ.tokens) = true ↔ CPDLModels N w θ) := by
    intro w θ hθ
    have hlt := List.idxOf_lt_length_iff.mpr hθ
    rw [(hwt_spec w).2 (fl.idxOf θ.tokens) hlt]
    have heq : flForm (fl.idxOf θ.tokens) = θ :=
      CPDLFormula.tokens_injective ((hflForm_tok _ hlt).trans (List.getElem_idxOf hlt))
    rw [heq]
  have hsameUniv : ∀ u v : W, cpdlSameUniv fl (worldType u) (worldType v) = true := by
    intro u v
    simp only [cpdlSameUniv_def]
    rw [List.all_eq_true]
    intro i hi
    rw [List.mem_range] at hi
    have hget : fl.getD i [] = (flForm i).tokens := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some,
        hflForm_tok i hi]
    rw [hget]
    cases hfi : flForm i with
    | box π ψ =>
      cases π with
      | univ =>
        simp only [CPDLFormula.tokens, CPDLProgram.tokens, List.cons_append, List.nil_append,
          beq_iff_eq]
        exact Bool.eq_iff_iff.mpr (by
          rw [(hwt_spec u).2 i hi, (hwt_spec v).2 i hi, hfi]
          simp [CPDLModels, CPDLRel])
      | _ => simp [CPDLFormula.tokens, CPDLProgram.tokens]
    | _ => simp [CPDLFormula.tokens]
  have hedge : ∀ (a : ℕ) (u v : W), (u, v) ∈ N.R a →
      cpdlEdgeOk fl a (worldType u) (worldType v) = true := by
    intro a u v huv
    simp only [cpdlEdgeOk_def]
    simp only [hsameUniv u v, Bool.true_and, List.all_eq_true]
    intro i hi
    rw [List.mem_range] at hi
    have hget : fl.getD i [] = (flForm i).tokens := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some,
        hflForm_tok i hi]
    have hmem_fi : (flForm i).tokens ∈ fl := by
      rw [hflForm_tok i hi]; exact List.getElem_mem hi
    rw [hget]
    cases hfi : flForm i with
    | box π ψ =>
      rw [hfi] at hmem_fi
      cases π with
      | act b =>
        simp only [CPDLFormula.tokens, CPDLProgram.tokens, List.cons_append, List.nil_append]
        by_cases hba : (b == a) = true
        · simp only [hba, ↓reduceIte, Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff]
          have hba' : b = a := beq_iff_eq.mp hba
          subst hba'
          by_cases hbu : (worldType u).testBit i = true
          · right
            have hmod := ((hwt_spec u).2 i hi).mp hbu
            rw [hfi] at hmod
            have hψfl : ψ.tokens ∈ fl :=
              hspec.2.2.2.2 _ hmem_fi ψ.tokens (by rw [flExpandTok_formula]; simp)
            exact (hwt_bit v hψfl).mpr (hmod v huv)
          · exact Or.inl hbu
        · simp [hba]
      | _ => simp [CPDLFormula.tokens, CPDLProgram.tokens]
    | _ => simp [CPDLFormula.tokens]
  have hlocal_w : ∀ w : W, cpdlLocalOk fl (worldType w) = true := by
    intro w
    rw [cpdlLocalOk_def]
    rw [List.all_eq_true]
    intro i hi
    rw [List.mem_range] at hi
    have hget : fl.getD i [] = (flForm i).tokens := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some,
        hflForm_tok i hi]
    have hmem_fi : (flForm i).tokens ∈ fl := by
      rw [hflForm_tok i hi]; exact List.getElem_mem hi
    dsimp only
    rw [hget]
    cases hfi : flForm i with
    | atom _ => simp [CPDLFormula.tokens]
    | neg ψ =>
      rw [hfi] at hmem_fi
      have hψfl : ψ.tokens ∈ fl :=
        hspec.2.2.2.2 _ hmem_fi ψ.tokens (by rw [flExpandTok_formula]; simp)
      simp only [CPDLFormula.tokens, beq_iff_eq]
      exact Bool.eq_iff_iff.mpr (by
        rw [(hwt_spec w).2 i hi, hfi, CPDLModels, Bool.not_eq_true', Bool.eq_false_iff]
        exact not_congr (hwt_bit w hψfl).symm)
    | imp ψ χ =>
      rw [hfi] at hmem_fi
      have hψfl : ψ.tokens ∈ fl :=
        hspec.2.2.2.2 _ hmem_fi ψ.tokens (by rw [flExpandTok_formula]; simp)
      have hχfl : χ.tokens ∈ fl :=
        hspec.2.2.2.2 _ hmem_fi χ.tokens (by rw [flExpandTok_formula]; simp)
      have hl1 : (cpdlLens ((.imp, 0) :: (ψ.tokens ++ χ.tokens))).getD 1 1 = ψ.tokens.length := by
        simpa [CPDLFormula.tokens] using cpdlLens_getD_formula
          (show (CPDLFormula.imp ψ χ).tokens = [(.imp, 0)] ++ ψ.tokens ++ χ.tokens by
            simp [CPDLFormula.tokens])
      simp only [CPDLFormula.tokens]
      simp only [hl1, List.take_left, List.drop_left, beq_iff_eq]
      exact Bool.eq_iff_iff.mpr (by
        rw [(hwt_spec w).2 i hi, hfi, CPDLModels, Bool.or_eq_true, Bool.not_eq_true',
          Bool.eq_false_iff, ← hwt_bit w hψfl, ← hwt_bit w hχfl]; tauto)
    | box π ψ =>
      rw [hfi] at hmem_fi
      have hlp : (cpdlLens ((.box, 0) :: (π.tokens ++ ψ.tokens))).getD 1 1 = π.tokens.length := by
        simpa [CPDLFormula.tokens] using cpdlLens_getD_prog
          (show (CPDLFormula.box π ψ).tokens = [(.box, 0)] ++ π.tokens ++ ψ.tokens by
            simp [CPDLFormula.tokens])
      simp only [CPDLFormula.tokens]
      simp only [hlp, List.take_left, List.drop_left]
      cases π with
      | act _ => simp [CPDLProgram.tokens]
      | univ =>
        have hψfl : ψ.tokens ∈ fl :=
          hspec.2.2.2.2 _ hmem_fi ψ.tokens (by rw [flExpandTok_formula]; simp)
        simp only [CPDLProgram.tokens, Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff]
        by_cases hb : (worldType w).testBit i = true
        · right
          have hmod := ((hwt_spec w).2 i hi).mp hb
          rw [hfi] at hmod
          exact (hwt_bit w hψfl).mpr (hmod w trivial)
        · exact Or.inl hb
      | test χ =>
        have hχfl : χ.tokens ∈ fl :=
          hspec.2.2.2.2 _ hmem_fi χ.tokens (by rw [flExpandTok_formula]; simp)
        have hψfl : ψ.tokens ∈ fl :=
          hspec.2.2.2.2 _ hmem_fi ψ.tokens (by rw [flExpandTok_formula]; simp)
        simp only [CPDLProgram.tokens, beq_iff_eq]
        exact Bool.eq_iff_iff.mpr (by
          rw [(hwt_spec w).2 i hi, hfi, CPDLModels, Bool.or_eq_true, Bool.not_eq_true',
            Bool.eq_false_iff]
          simp only [CPDLRel, and_imp, forall_eq']
          rw [← hwt_bit w hχfl, ← hwt_bit w hψfl]; tauto)
      | cup α β =>
        have h1 : (CPDLFormula.box α ψ).tokens ∈ fl :=
          hspec.2.2.2.2 _ hmem_fi _ (by rw [flExpandTok_formula]; simp)
        have h2 : (CPDLFormula.box β ψ).tokens ∈ fl :=
          hspec.2.2.2.2 _ hmem_fi _ (by rw [flExpandTok_formula]; simp)
        have hl1 : (cpdlLens ((.cup, 0) :: (α.tokens ++ β.tokens))).getD 1 1 =
            α.tokens.length := by
          simpa [CPDLProgram.tokens] using cpdlLens_getD_prog
            (show (CPDLProgram.cup α β).tokens = [(.cup, 0)] ++ α.tokens ++ β.tokens by
              simp [CPDLProgram.tokens])
        simp only [CPDLProgram.tokens, hl1, List.take_left, List.drop_left, beq_iff_eq]
        exact Bool.eq_iff_iff.mpr (by
          rw [(hwt_spec w).2 i hi, hfi, Bool.and_eq_true]
          have hb1 := hwt_bit w h1; have hb2 := hwt_bit w h2
          simp only [CPDLFormula.tokens] at hb1 hb2
          rw [hb1, hb2]
          simp only [CPDLModels, CPDLRel]
          exact ⟨fun h => ⟨fun u hu => h u (Or.inl hu), fun u hu => h u (Or.inr hu)⟩,
            fun ⟨h1, h2⟩ u hu => hu.elim (h1 u) (h2 u)⟩)
      | seq α β =>
        have h1 : (CPDLFormula.box α (.box β ψ)).tokens ∈ fl :=
          hspec.2.2.2.2 _ hmem_fi _ (by rw [flExpandTok_formula]; simp)
        have hl1 : (cpdlLens ((.seq, 0) :: (α.tokens ++ β.tokens))).getD 1 1 =
            α.tokens.length := by
          simpa [CPDLProgram.tokens] using cpdlLens_getD_prog
            (show (CPDLProgram.seq α β).tokens = [(.seq, 0)] ++ α.tokens ++ β.tokens by
              simp [CPDLProgram.tokens])
        simp only [CPDLProgram.tokens, hl1, List.take_left, List.drop_left, beq_iff_eq]
        exact Bool.eq_iff_iff.mpr (by
          rw [(hwt_spec w).2 i hi, hfi]
          have hb1 := hwt_bit w h1
          simp only [CPDLFormula.tokens] at hb1
          rw [hb1]
          simp only [CPDLModels, CPDLRel]
          exact ⟨fun h z hxz y hzy => h y ⟨z, hxz, hzy⟩,
            fun h y ⟨z, hxz, hzy⟩ => h z hxz y hzy⟩)
      | star α =>
        have hψfl : ψ.tokens ∈ fl :=
          hspec.2.2.2.2 _ hmem_fi ψ.tokens (by rw [flExpandTok_formula]; simp)
        have h1 : (CPDLFormula.box α (.box (.star α) ψ)).tokens ∈ fl :=
          hspec.2.2.2.2 _ hmem_fi _ (by rw [flExpandTok_formula]; simp)
        simp only [CPDLProgram.tokens, beq_iff_eq]
        exact Bool.eq_iff_iff.mpr (by
          rw [(hwt_spec w).2 i hi, hfi, Bool.and_eq_true, hwt_bit w hψfl]
          have hb1 := hwt_bit w h1
          simp only [CPDLFormula.tokens, CPDLProgram.tokens] at hb1
          rw [hb1]
          simp only [CPDLModels, CPDLRel]
          constructor
          · intro h; exact ⟨h w Relation.ReflTransGen.refl,
              fun z hxz y hzy => h y (Relation.ReflTransGen.head hxz hzy)⟩
          · rintro ⟨h0, hs⟩ y hrt
            cases hrt using Relation.ReflTransGen.head_induction_on with
            | refl => exact h0
            | head hxz hzy => exact hs _ hxz y hzy)
  have hsurv : ∀ k (w : W), ((cpdlElimStep fl progs M)^[k] init).getD (worldType w) false =
      true := by
    intro k
    induction k with
    | zero =>
      intro w
      have hlt := (hwt_spec w).1
      rw [Function.iterate_zero_apply, getD_map_range M (cpdlLocalOk fl) _ false hlt]
      exact hlocal_w w
    | succ k ih =>
      set alive := (cpdlElimStep fl progs M)^[k] init
      have hrel_eval : ∀ n (π : CPDLProgram), π.tokens.length ≤ n → π.tokens ∈ progs →
          ∀ u v : W, CPDLRel N π u v →
            ((evalAllProgs fl progs M alive).getD (progs.idxOf π.tokens) []).getD
              (worldType u * M + worldType v) false = true := by
        intro n
        induction n with
        | zero => intro π h; exact absurd h (Nat.not_le.mpr π.tokens_length_pos)
        | succ n ihn =>
          intro π hlen hπ u v hrel
          rw [heval_mat_aux fl progs M alive π hπ]
          have htu := (hwt_spec u).1; have htv := (hwt_spec v).1
          have hidx := hidx_lt (worldType u) (worldType v) htu htv
          have htake_get : ∀ {p : List CPDLToken} {α : CPDLProgram},
              progs.idxOf α.tokens < progs.idxOf p →
              ((evalAllProgs fl progs M alive).take (progs.idxOf p)).getD
                (progs.idxOf α.tokens) [] =
              (evalAllProgs fl progs M alive).getD (progs.idxOf α.tokens) [] := fun hlt => by
            rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
              List.getElem?_take_of_lt hlt]
          cases π with
          | act a =>
            simp only [CPDLProgram.tokens, evalOneProg_act,
              getD_map_range (M * M) _ _ false hidx, hdiv _ _ htv, hmod _ _ htv,
              Bool.and_eq_true]
            exact ⟨⟨ih u, ih v⟩, hedge a u v hrel⟩
          | univ =>
            simp only [CPDLProgram.tokens, evalOneProg_univ,
              getD_map_range (M * M) _ _ false hidx, hdiv _ _ htv, hmod _ _ htv,
              Bool.and_eq_true]
            exact ⟨⟨ih u, ih v⟩, hsameUniv u v⟩
          | test χ =>
            rcases hrel with ⟨rfl, hmodχ⟩
            simp only [CPDLProgram.tokens, evalOneProg_test,
              getD_map_range (M * M) _ _ false hidx, hdiv _ _ htu, hmod _ _ htu,
              Bool.and_eq_true, beq_self_eq_true, and_true]
            exact ⟨ih u, (hwt_bit u (test_mem_cpdlFLTokens φ hπ)).mpr hmodχ⟩
          | cup α β =>
            have hlt1 : progs.idxOf α.tokens < progs.idxOf ((.cup, 0) :: (α.tokens ++ β.tokens)) :=
              (subprog_idxOf_lt φ hπ).1
            have hlt2 : progs.idxOf β.tokens < progs.idxOf ((.cup, 0) :: (α.tokens ++ β.tokens)) :=
              (subprog_idxOf_lt φ hπ).2
            have hα :=
              List.idxOf_lt_length_iff.mp (lt_trans hlt1 (List.idxOf_lt_length_iff.mpr hπ))
            have hβ :=
              List.idxOf_lt_length_iff.mp (lt_trans hlt2 (List.idxOf_lt_length_iff.mpr hπ))
            have hl1 : (cpdlLens ((.cup, 0) :: (α.tokens ++ β.tokens))).getD 1 1 =
                α.tokens.length := by
              simpa [CPDLProgram.tokens] using cpdlLens_getD_prog
                (show (CPDLProgram.cup α β).tokens = [(.cup, 0)] ++ α.tokens ++ β.tokens by
                  simp [CPDLProgram.tokens])
            simp only [CPDLProgram.tokens, evalOneProg_cup, hl1, List.take_left, List.drop_left,
              htake_get hlt1, htake_get hlt2, getD_map_range (M * M) _ _ false hidx,
              Bool.or_eq_true]
            simp only [CPDLProgram.tokens, List.length_cons, List.length_append] at hlen
            rcases hrel with h1 | h2
            · exact Or.inl (ihn α (by omega) hα u v h1)
            · exact Or.inr (ihn β (by omega) hβ u v h2)
          | seq α β =>
            obtain ⟨hlt1, hlt2, hα, hβ, hl1⟩ := cpdl_seq_subprog_lt φ hπ
            simp only [CPDLProgram.tokens, evalOneProg_seq, hl1, List.take_left, List.drop_left,
              htake_get hlt1, htake_get hlt2, getD_map_range (M * M) _ _ false hidx,
              hdiv _ _ htv, hmod _ _ htv, List.any_eq_true, List.mem_range, Bool.and_eq_true]
            simp only [CPDLProgram.tokens, List.length_cons, List.length_append] at hlen
            rcases hrel with ⟨w, huw, hwv⟩
            exact ⟨worldType w, (hwt_spec w).1,
              ihn α (by omega) hα u w huw, ihn β (by omega) hβ w v hwv⟩
          | star α =>
            have hlt1 : progs.idxOf α.tokens < progs.idxOf ((.star, 0) :: α.tokens) :=
              subprog_idxOf_lt_general φ hπ 1 (by omega)
                ⟨[(.star, 0)], [], rfl, by simp [CPDLProgram.tokens]⟩
            have hα :=
              List.idxOf_lt_length_iff.mp (lt_trans hlt1 (List.idxOf_lt_length_iff.mpr hπ))
            simp only [CPDLProgram.tokens, evalOneProg_star, htake_get hlt1,
              getD_map_range (M * M) _ _ false hidx, hdiv _ _ htv, hmod _ _ htv,
              Bool.and_eq_true]
            simp only [CPDLProgram.tokens, List.length_cons] at hlen
            refine ⟨⟨ih u, ih v⟩, (warshallReflTrans_iff M _ htu htv).mpr ?_⟩
            have hstar_ind : ∀ b : W, Relation.ReflTransGen (CPDLRel N α) u b →
                Relation.ReflTransGen
                  (fun x y : Fin M => ((List.range (M * M)).map fun idx =>
                    alive.getD (idx / M) false && alive.getD (idx % M) false &&
                      ((evalAllProgs fl progs M alive).getD (progs.idxOf α.tokens) []).getD
                        idx false).getD (x.val * M + y.val) false = true)
                  ⟨worldType u, htu⟩ ⟨worldType b, (hwt_spec b).1⟩ := by
              intro b hb
              induction hb with
              | refl => exact Relation.ReflTransGen.refl
              | @tail a c _ hstep ihs =>
                have hta := (hwt_spec a).1; have htc := (hwt_spec c).1
                have hac := hidx_lt (worldType a) (worldType c) hta htc
                have hstep' : ((List.range (M * M)).map fun idx =>
                    alive.getD (idx / M) false && alive.getD (idx % M) false &&
                      ((evalAllProgs fl progs M alive).getD (progs.idxOf α.tokens) []).getD
                        idx false).getD (worldType a * M + worldType c) false = true := by
                  simp only [getD_map_range (M * M) _ _ false hac, hdiv _ _ htc, hmod _ _ htc,
                    Bool.and_eq_true]
                  exact ⟨⟨ih a, ih c⟩, ihn α (by omega) hα a c hstep⟩
                exact Relation.ReflTransGen.tail ihs hstep'
            exact hstar_ind v hrel
      intro w
      rw [Function.iterate_succ_apply']
      rw [cpdlElimStep_def]
      have htw := (hwt_spec w).1
      simp only [getD_map_range M _ _ false htw, Bool.and_eq_true, List.all_eq_true]
      refine ⟨ih w, fun i hi => ?_⟩
      rw [List.mem_range] at hi
      by_cases hbi : (worldType w).testBit i = true
      · simp [hbi]
      · have hbf : (worldType w).testBit i = false := Bool.eq_false_iff.mpr hbi
        simp only [hbf, Bool.false_eq_true, ↓reduceIte]
        have hget : fl.getD i [] = (flForm i).tokens := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some,
            hflForm_tok i hi]
        have hmem_fi : (flForm i).tokens ∈ fl := by
          rw [hflForm_tok i hi]; exact List.getElem_mem hi
        have hnotmod : ¬ CPDLModels N w (flForm i) := fun hm => hbi (((hwt_spec w).2 i hi).mpr hm)
        rw [hget]
        cases hfi : flForm i with
        | box π ψ =>
          rw [hfi] at hmem_fi hnotmod
          simp only [CPDLModels, not_forall] at hnotmod
          rcases hnotmod with ⟨v, hrv, hnv⟩
          have hlp : (cpdlLens ((.box, 0) :: (π.tokens ++ ψ.tokens))).getD 1 1 =
              π.tokens.length := by
            simpa [CPDLFormula.tokens] using cpdlLens_getD_prog
              (show (CPDLFormula.box π ψ).tokens = [(.box, 0)] ++ π.tokens ++ ψ.tokens by
                simp [CPDLFormula.tokens])
          simp only [CPDLFormula.tokens]
          simp only [hlp, List.take_left, List.drop_left]
          cases π with
          | act a =>
            have hψfl : ψ.tokens ∈ fl :=
              hspec.2.2.2.2 _ hmem_fi ψ.tokens (by rw [flExpandTok_formula]; simp)
            simp only [CPDLProgram.tokens, List.any_eq_true, List.mem_range,
              Bool.and_eq_true, Bool.not_eq_true']
            exact ⟨worldType v, (hwt_spec v).1, ⟨ih v, hedge a w v hrv⟩,
              Bool.eq_false_iff.mpr fun ht => hnv ((hwt_bit v hψfl).mp ht)⟩
          | univ =>
            have hψfl : ψ.tokens ∈ fl :=
              hspec.2.2.2.2 _ hmem_fi ψ.tokens (by rw [flExpandTok_formula]; simp)
            simp only [CPDLProgram.tokens, List.any_eq_true, List.mem_range,
              Bool.and_eq_true, Bool.not_eq_true']
            exact ⟨worldType v, (hwt_spec v).1, ⟨ih v, hsameUniv w v⟩,
              Bool.eq_false_iff.mpr fun ht => hnv ((hwt_bit v hψfl).mp ht)⟩
          | star α =>
            have hψfl : ψ.tokens ∈ fl :=
              hspec.2.2.2.2 _ hmem_fi ψ.tokens (by rw [flExpandTok_formula]; simp)
            have hπ : (CPDLProgram.star α).tokens ∈ progs := prog_mem_cpdlProgTokens hmem_fi
            simp only [CPDLProgram.tokens, List.any_eq_true, List.mem_range,
              Bool.and_eq_true, Bool.not_eq_true']
            exact ⟨worldType v, (hwt_spec v).1,
              ⟨ih v, hrel_eval _ (.star α) le_rfl hπ w v hrv⟩,
              Bool.eq_false_iff.mpr fun ht => hnv ((hwt_bit v hψfl).mp ht)⟩
          | test _ | cup _ _ | seq _ _ =>
            simp [CPDLProgram.tokens]
        | atom _ | neg _ | imp _ _ => simp [CPDLFormula.tokens]
  simp only [cpdlSatDecide_def]
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true]
  exact ⟨worldType w₀, (hwt_spec w₀).1, hsurv M w₀, (hwt_bit w₀ hspec.1).mpr hmod0⟩

/-- Soundness and completeness of the Pratt-style type-elimination algorithm `cpdlSatDecide`
when invoked with `M = 2 ^ φ.tokens.length`. -/
theorem cpdlSatDecide_iff (φ : CPDLFormula) :
    cpdlSatDecide (φ, 2 ^ φ.tokens.length) = true ↔ φ ∈ CPDLSat :=
  ⟨cpdlSatDecide_sound φ, cpdlSatDecide_complete φ⟩

end Papers.arxiv_2504_01733
