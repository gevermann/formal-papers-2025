module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind, Srijan Chakraborty, Samir Datta,
   "Derandomizing Isolation In Catalytic Logspace", arXiv:2512.09374,
   https://arxiv.org/abs/2512.09374. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_09374.BerkDetTC1
public import Papers.arxiv_2512_09374.BinomSqrtTC1Uniform
public import Papers.arxiv_2512_09374.KasteleynTC1Uniform
public import Papers.arxiv_2512_09374.ThresholdCatalytic
public import Papers.arxiv_2512_09374.SearchToDecisionQReader
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatPrime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FindCode
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Shared `UniformTC1` Combinators for Catalytic Search Applications

Reusable logspace-uniform `TC¹` circuit combinators supporting all three applications in
Corollary `cor:srchalgos` (`search.tex`):

1. **`UniformBlockSpec.comap`**: reindex any logspace-uniform block along a logspace parameter map.
2. **`strictMonoFloor`**: monotone logspace-computable floor inverse of any strictly monotone
   function `f : ℕ → ℕ` with `f 0 = 0`, used to recover instance parameters from encoded length.
3. **`parBerkBlock` / `parBerkUniform`**: parallel Berkowitz polynomial determinant across all
   primes `p ≤ Pmax` (`depth = 8 * berkLog s + 2`, independent of `p`), preserving carry wires.
4. **`parBerkDetSqrtBlock` / `parBerkDetSqrtUniform`**: parallel Berkowitz polynomial determinant
   followed by binomial square-root coefficient zero-testing across all primes `p ≤ Pmax`
   (`depth = 8 * berkLog s + 4 * sqrtLog D + 12`, independent of `p`), preserving carry wires.
5. **`litExpandBlock` / `litExpandUniform`**: 1-layer input literal expansion (`x[k]` and `!x[k]`).
-/

public section

namespace Papers.arxiv_2512_09374

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.ComputableInSpace
  Cslib.Complexity Polynomial Matrix

/-! ### 1. `strictMonoFloor` -/

section UniformComap

/-- Logspace-computable floor inverse of a strictly monotone `f : ℕ → ℕ` with `f 0 = 0`:
returns the unique `k ≤ n` satisfying `f k ≤ n < f (k + 1)`. -/
@[expose] def strictMonoFloor (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  (Cslib.findCode (fun k => decide (n < f (k + 1))) 0 (n + 1)).getD 0

theorem strictMonoFloor_spec {f : ℕ → ℕ} (hf : StrictMono f) (hf0 : f 0 = 0) (n : ℕ) :
    strictMonoFloor f n ≤ n ∧ f (strictMonoFloor f n) ≤ n ∧ n < f (strictMonoFloor f n + 1) := by
  have hle_self : ∀ k, k ≤ f k := hf.id_le
  have hex : ∃ k, n < f (k + 1) := ⟨n, lt_of_lt_of_le (Nat.lt_succ_self n) (hle_self (n + 1))⟩
  classical
  let k0 := Nat.find hex
  have hk0_spec : n < f (k0 + 1) := Nat.find_spec hex
  have hk0_le : k0 ≤ n := Nat.find_min' hex (lt_of_lt_of_le (Nat.lt_succ_self n) (hle_self (n + 1)))
  have hfind : Cslib.findCode (fun k => decide (n < f (k + 1))) 0 (n + 1) = some k0 := by
    rw [Cslib.findCode_eq]
    refine List.find?_eq_some_iff_getElem.mpr ⟨by simp [hk0_spec], k0, by simp; omega, ?_, ?_⟩
    · rw [List.getElem_range']; omega
    · intro j hj
      rw [List.getElem_range']
      have hnot : ¬ n < f (j + 1) := Nat.find_min hex (by omega)
      simp [hnot]
  have heq : strictMonoFloor f n = k0 := by simp [strictMonoFloor, hfind]
  rw [heq]
  refine ⟨hk0_le, ?_, hk0_spec⟩
  cases hk0 : k0 with
  | zero => rw [hf0]; exact Nat.zero_le _
  | succ m =>
    have hnot : ¬ n < f (m + 1) := Nat.find_min hex (by omega)
    omega

theorem strictMonoFloor_le {f : ℕ → ℕ} (hf : StrictMono f) (hf0 : f 0 = 0) (n : ℕ) :
    strictMonoFloor f n ≤ n :=
  (strictMonoFloor_spec hf hf0 n).1

theorem strictMonoFloor_mono {f : ℕ → ℕ} (hf : StrictMono f) (hf0 : f 0 = 0) :
    Monotone (strictMonoFloor f) := by
  intro a b hab
  obtain ⟨_, hfa, _⟩ := strictMonoFloor_spec hf hf0 a
  obtain ⟨_, _, hfb⟩ := strictMonoFloor_spec hf hf0 b
  by_contra hgt
  push Not at hgt
  have hlt : strictMonoFloor f b + 1 ≤ strictMonoFloor f a := hgt
  have h1 : f (strictMonoFloor f b + 1) ≤ f (strictMonoFloor f a) := hf.monotone hlt
  omega

theorem strictMonoFloor_self {f : ℕ → ℕ} (hf : StrictMono f) (hf0 : f 0 = 0) (k : ℕ) :
    strictMonoFloor f (f k) = k := by
  obtain ⟨_, h1, h2⟩ := strictMonoFloor_spec hf hf0 (f k)
  have hle1 : strictMonoFloor f (f k) ≤ k := by
    by_contra hgt; push Not at hgt
    have := hf hgt; omega
  have hle2 : k ≤ strictMonoFloor f (f k) := by
    by_contra hlt; push Not at hlt
    have := hf.monotone (show k ≥ strictMonoFloor f (f k) + 1 by omega); omega
  omega

theorem budget_strictMonoFloor {f : ℕ → ℕ}
    (hf : ComputableInSpace f encNat encNat (fun k => (encNat k).length)) :
    ComputableInSpace (strictMonoFloor f) encNat encNat (fun n => (encNat n).length) := by
  have htest : ComputableInSpace (fun p : ℕ × ℕ => decide (p.1 < f (p.2 + 1)))
      (encPair encNat encNat) encBool (fun p => (encPair encNat encNat p).length) :=
    budget_natLt (fst encNat encNat)
      (budget_comp_linear hf (budget_natSucc (snd encNat encNat)))
  have hid : ComputableInSpace (fun n : ℕ => n) encNat encNat (fun n => (encNat n).length) :=
    budget_id ⟨1, fun _ => by simp⟩
  have hargs := budget_prod hid (budget_prod (budget_const (encB := encNat) 0) (budget_natSucc hid))
  exact (budget_optionGetD 0
    (budget_comp_linear (ComputableInSpace.findCode htest) hargs)).of_enc_eq fun _ => rfl

end UniformComap

/-! ### 2. Effective Primes and Parallel Berkowitz Determinant (`parBerkBlock`) -/

section ParBerkDet

/-- Map any candidate `p : ℕ` to `p` if prime, else `2` (always `≥ 2` and `≤ max p 2`). -/
@[expose] def effPrime (p : ℕ) : ℕ :=
  if p.Prime then p else 2

theorem effPrime_ge_two (p : ℕ) : 2 ≤ effPrime p := by
  unfold effPrime; split_ifs with hp
  · exact hp.two_le
  · exact le_rfl

theorem effPrime_le (p : ℕ) : effPrime p ≤ max p 2 := by
  unfold effPrime; split_ifs <;> omega

theorem effPrime_of_prime {p : ℕ} (hp : p.Prime) : effPrime p = p := by
  simp [effPrime, hp]

theorem budget_effPrime {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ} {p : α → ℕ}
    (hp : ComputableInSpace p encIn encNat Bs) :
    ComputableInSpace (fun x => effPrime (p x)) encIn encNat Bs :=
  (budget_ite (budget_comp_linear ComputableInSpace.natPrime hp) hp
    (budget_const (encB := encNat) 2)).of_enc_eq fun x => congrArg encNat <| by
      unfold effPrime; simp only [decide_eq_true_eq]

theorem berkDetWidth_mono_p {p₁ p₂ s D : ℕ} (hp : p₁ ≤ p₂) :
    berkDetWidth p₁ s D ≤ berkDetWidth p₂ s D := by
  dsimp only [berkDetWidth_eq, berkW1_eq, berkW2_eq, berkWdiag_eq, immWidth_eq]
  have h1 : (p₁ + 1) ^ 2 ≤ (p₂ + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h2 := Nat.mul_le_mul_left (s * s)
    (Nat.add_le_add_right (Nat.mul_le_mul_left (2 * 2 ^ berkLog s * (berkN1 s D + 1) ^ 3) h1) 1)
  have h3 := Nat.mul_le_mul_left (s * (D + 1)) hp
  have h4 := Nat.add_le_add_right
    (Nat.mul_le_mul_left (2 * 2 ^ berkLog s * (berkN2 s D + 1) ^ 3) h1) 1
  omega

theorem immStepFanIn_mono {p₁ p₂ s₁ s₂ : ℕ} (hp : p₁ ≤ p₂) (hs : s₁ ≤ s₂) :
    immStepFanIn p₁ s₁ ≤ immStepFanIn p₂ s₂ := by
  dsimp only [immStepFanIn_eq]
  have h1 : s₁ * p₁ ^ 3 ≤ s₂ * p₂ ^ 3 := Nat.mul_le_mul hs (Nat.pow_le_pow_left hp 3)
  have h2 : s₁ * p₁ ≤ s₂ * p₂ := Nat.mul_le_mul hs hp
  omega

theorem berkDetBlock_fanInBound_le {p P s D : ℕ} (hp : p ≤ P) :
    (berkDetBlock p s D).fanInBound ≤ immStepFanIn P (berkN2 s D) := by
  have hfb : (berkDetBlock p s D).fanInBound =
      max (max (max 1 (max (immStepFanIn p (berkN1 s D)) 1)) 1)
        (max (immStepFanIn p (berkN2 s D)) 1) := rfl
  rw [hfb]
  have hN : berkN1 s D ≤ berkN2 s D := by dsimp only [berkN1_eq, berkN2_eq]; nlinarith
  have h1 : immStepFanIn p (berkN1 s D) ≤ immStepFanIn P (berkN2 s D) :=
    immStepFanIn_mono hp hN
  have h2 : immStepFanIn p (berkN2 s D) ≤ immStepFanIn P (berkN2 s D) :=
    immStepFanIn_mono hp le_rfl
  have h3 : 1 ≤ immStepFanIn P (berkN2 s D) := by dsimp only [immStepFanIn_eq]; omega
  omega

/-- Per-copy padded width for parallel Berkowitz determinant up to prime bound `Pmax`. -/
@[expose] def parBerkCopyW (Pmax s D : ℕ) : ℕ :=
  berkDetWidth (max Pmax 2) s D

theorem parBerkCopyW_eq (Pmax s D : ℕ) :
    parBerkCopyW Pmax s D = berkDetWidth (max Pmax 2) s D := rfl

/-- Total width `carry + (Pmax + 1) * parBerkCopyW Pmax s D` for `parBerkBlock`. -/
@[expose] def parBerkWidth (carry Pmax s D : ℕ) : ℕ :=
  carry + (Pmax + 1) * parBerkCopyW Pmax s D

theorem parBerkWidth_eq (carry Pmax s D : ℕ) :
    parBerkWidth carry Pmax s D = carry + (Pmax + 1) * parBerkCopyW Pmax s D := rfl

/-- Parallel Berkowitz polynomial determinant block running `berkDetBlock (effPrime p) s D` for
every `p ≤ Pmax`, shifted past `carry` carry-through wires. -/
@[expose] def parBerkBlock (carry Pmax s D : ℕ) : LayeredBlock (parBerkWidth carry Pmax s D) :=
  (LayeredBlock.parRep (K := Pmax + 1) (W := parBerkCopyW Pmax s D) (D := 8 * berkLog s + 2)
    (fun p => (berkDetBlock (effPrime p.val) s D).padRight
      (show berkDetWidth (effPrime p.val) s D ≤ parBerkCopyW Pmax s D from
        berkDetWidth_mono_p (effPrime_le p.val |>.trans (max_le_max_right 2 (by omega)))))
    (fun p => show ((berkDetBlock (effPrime p.val) s D).padRight _).depth = 8 * berkLog s + 2 from
      berkDetBlock_depth (effPrime p.val) s D)
    (immStepFanIn (max Pmax 2) (berkN2 s D))
    (fun p => by
      dsimp only [LayeredBlock.padRight_fanInBound]
      have h1 := berkDetBlock_fanInBound_le (s := s) (D := D)
        ((effPrime_le p.val).trans (max_le_max_right 2 (Nat.lt_succ_iff.mp p.isLt)))
      have h2 : 1 ≤ immStepFanIn (max Pmax 2) (berkN2 s D) := by dsimp only [immStepFanIn_eq]; omega
      omega)).shift carry

theorem parBerkBlock_depth (carry Pmax s D : ℕ) :
    (parBerkBlock carry Pmax s D).depth = 8 * berkLog s + 2 := rfl

theorem parBerkBlock_eval_carry {carry Pmax s D : ℕ} (x : Fin (parBerkWidth carry Pmax s D) → Bool)
    (i : Fin carry) :
    (parBerkBlock carry Pmax s D).eval x ⟨i.val, by unfold parBerkWidth; omega⟩ =
      x ⟨i.val, by unfold parBerkWidth; omega⟩ := by
  dsimp only [parBerkBlock, parBerkWidth] at x ⊢
  rw [LayeredBlock.eval_shift]
  simp [i.isLt]

theorem parBerkBlock_eval {carry Pmax s D p : ℕ} (hp_le : p ≤ Pmax) (hp : p.Prime) (hs : 0 < s)
    (A : Matrix (Fin s) (Fin s) (ZMod p)[X]) (x : Fin (parBerkWidth carry Pmax s D) → Bool)
    (hx : EncodesPolyMat (D := D) A (fun w : Fin (berkDetWidth p s D) =>
      x ⟨carry + p * parBerkCopyW Pmax s D + w.val, by
        unfold parBerkWidth
        have hle := berkDetWidth_mono_p (s := s) (D := D) (hp_le.trans (le_max_left Pmax 2))
        have hw : w.val < parBerkCopyW Pmax s D := lt_of_lt_of_le w.isLt hle
        have h1 := LayeredBlock.mul_add_lt_mul (K := Pmax + 1) (W := parBerkCopyW Pmax s D)
          (Nat.lt_succ_of_le hp_le) hw
        omega⟩))
    (d : Fin (D + 1)) (c : Fin p) :
    let hle := berkDetWidth_mono_p (s := s) (D := D) (hp_le.trans (le_max_left Pmax 2))
    let w := berkDetOutWire p s D d.val c.val
    (parBerkBlock carry Pmax s D).eval x ⟨carry + p * parBerkCopyW Pmax s D + w, by
      unfold parBerkWidth
      have hw : w < parBerkCopyW Pmax s D :=
        lt_of_lt_of_le (berkDetOutWire_lt_width d.isLt c.isLt) hle
      have h1 := LayeredBlock.mul_add_lt_mul (K := Pmax + 1) (W := parBerkCopyW Pmax s D)
        (Nat.lt_succ_of_le hp_le) hw
      omega⟩ =
      decide ((((-1) ^ s * A.det).coeff d.val).val = c.val) := by
  intro hle w
  have hw_lt : w < berkDetWidth p s D := berkDetOutWire_lt_width d.isLt c.isLt
  have hw_copy : w < parBerkCopyW Pmax s D := lt_of_lt_of_le hw_lt hle
  have hlt_tot : p * parBerkCopyW Pmax s D + w < (Pmax + 1) * parBerkCopyW Pmax s D :=
    LayeredBlock.mul_add_lt_mul (Nat.lt_succ_of_le hp_le) hw_copy
  dsimp only [parBerkBlock, parBerkWidth] at x hx ⊢
  rw [LayeredBlock.eval_shift]
  have hge : ¬ carry + p * parBerkCopyW Pmax s D + w < carry := by omega
  rw [dite_eq_right hge]
  have hsub : carry + p * parBerkCopyW Pmax s D + w - carry =
      p * parBerkCopyW Pmax s D + w := by omega
  have hidx : (⟨carry + p * parBerkCopyW Pmax s D + w - carry, by omega⟩ :
      Fin ((Pmax + 1) * parBerkCopyW Pmax s D)) =
      ⟨p * parBerkCopyW Pmax s D + w, hlt_tot⟩ := Fin.ext hsub
  rw [hidx, LayeredBlock.eval_parRep _ _ _ _ _ ⟨p, Nat.lt_succ_of_le hp_le⟩ ⟨w, hw_copy⟩]
  have hep : effPrime p = p := effPrime_of_prime hp
  have hle' : berkDetWidth p s D ≤ parBerkCopyW Pmax s D := hle
  have hpad : ∀ p₁ p₂ (h1 : berkDetWidth p₁ s D ≤ parBerkCopyW Pmax s D)
      (h2 : berkDetWidth p₂ s D ≤ parBerkCopyW Pmax s D), p₁ = p₂ →
      (berkDetBlock p₁ s D).padRight h1 = (berkDetBlock p₂ s D).padRight h2 := by
    rintro p₁ _ h1 h2 rfl; rfl
  have hsingle := hpad (effPrime p) p
    (berkDetWidth_mono_p ((effPrime_le p).trans (max_le_max_right 2 hp_le))) hle' hep
  rw [hsingle, LayeredBlock.eval_padRight, dite_eq_left hw_lt]
  have hfun : (fun i : Fin (berkDetWidth p s D) =>
      x ⟨carry + (p * parBerkCopyW Pmax s D + i.val), by
        have h1 := LayeredBlock.mul_add_lt_mul (K := Pmax + 1) (W := parBerkCopyW Pmax s D)
          (Nat.lt_succ_of_le hp_le) (lt_of_lt_of_le i.isLt hle)
        omega⟩) =
      (fun i : Fin (berkDetWidth p s D) =>
        x ⟨carry + p * parBerkCopyW Pmax s D + i.val, by
          have h1 := LayeredBlock.mul_add_lt_mul (K := Pmax + 1) (W := parBerkCopyW Pmax s D)
            (Nat.lt_succ_of_le hp_le) (lt_of_lt_of_le i.isLt hle)
          omega⟩) := by
    funext i; congr 1; exact Fin.ext (by dsimp; omega)
  rw [hfun]
  exact berkDetBlock_eval hp.two_le hs A _ hx d c

theorem to_encParam3 {α : Type} {encIn : α ↪ List Bool} {f : α → Param3} {B : α → ℕ}
    (h : ComputableInSpace f encIn (encPair encNat (encPair encNat encNat)) B) :
    ComputableInSpace f encIn encParam3 B := h

theorem to_encParam2 {α : Type} {encIn : α ↪ List Bool} {f : α → Param2} {B : α → ℕ}
    (h : ComputableInSpace f encIn (encPair encNat encNat) B) :
    ComputableInSpace f encIn encParam2 B := h

/-- Logspace-uniform `UniformBlockSpec` for `parBerkBlock`. -/
@[expose] def parBerkUniform (carryFn PmaxFn sFn DFn : ℕ → ℕ)
    (hcarry : ComputableInSpace carryFn encNat encNat (fun L => (encNat L).length))
    (hPmax : ComputableInSpace PmaxFn encNat encNat (fun L => (encNat L).length))
    (hs : ComputableInSpace sFn encNat encNat (fun L => (encNat L).length))
    (hD : ComputableInSpace DFn encNat encNat (fun L => (encNat L).length))
    (hLog : (fun L => berkLog (sFn L)) ≼ fun L => (encNat L).length) :
    UniformBlockSpec encNat (fun L => parBerkWidth (carryFn L) (PmaxFn L) (sFn L) (DFn L)) :=
  let hL := fst encNat encNat
  let hp := snd encNat encNat
  let hPmaxL := budget_comp_linear hPmax hL
  let hP2L := budget_natMax hPmaxL (budget_const (encB := encNat) 2)
  let hsL := budget_comp_linear hs hL
  let hDL := budget_comp_linear hD hL
  let hep := budget_effPrime hp
  let hClamp := budget_natMin hep hP2L
  have hMap : ComputableInSpace (fun q : ℕ × ℕ => (min (effPrime q.2) (max (PmaxFn q.1) 2),
      sFn q.1, DFn q.1)) (encPair encNat encNat) encParam3
      (fun q => (encPair encNat encNat q).length) :=
    to_encParam3 (budget_prod hClamp (budget_prod hsL hDL))
  let hCopyW_pair : ComputableInSpace (fun q : ℕ × ℕ => parBerkCopyW (PmaxFn q.1) (sFn q.1)
      (DFn q.1)) (encPair encNat encNat) encNat (fun q => (encPair encNat encNat q).length) :=
    (budget_comp_linear (f := fun q : ℕ × ℕ => (max (PmaxFn q.1) 2, sFn q.1, DFn q.1))
      berkParam_Wtot_inSpace (budget_prod hP2L (budget_prod hsL hDL))).of_enc_eq fun _ => rfl
  let hInner : UniformBlockSpec (encPair encNat encNat)
      (fun q => parBerkCopyW (PmaxFn q.1) (sFn q.1) (DFn q.1)) :=
    (berkDetUniformBlock.comap _ hMap).padRight
      (fun q => parBerkCopyW (PmaxFn q.1) (sFn q.1) (DFn q.1))
      (fun q => by rw [parBerkCopyW_eq]; exact berkDetWidth_mono_p (min_le_right _ _))
      hCopyW_pair
  let hCopyW : ComputableInSpace (fun L => parBerkCopyW (PmaxFn L) (sFn L) (DFn L))
      encNat encNat (fun L => (encNat L).length) :=
    (budget_comp_linear (f := fun L : ℕ => (max (PmaxFn L) 2, sFn L, DFn L))
      berkParam_Wtot_inSpace
      (budget_prod (budget_natMax hPmax (budget_const (encB := encNat) 2))
        (budget_prod hs hD))).of_enc_eq fun _ => rfl
  let hN2 := budget_natMul (budget_natSucc hs) (budget_natSucc hD)
  let hP2 := budget_natMax hPmax (budget_const (encB := encNat) 2)
  let hFan : ComputableInSpace (fun L => immStepFanIn (max (PmaxFn L) 2) (berkN2 (sFn L) (DFn L)))
      encNat encNat (fun L => (encNat L).length) :=
    (budget_natAdd
      (budget_natAdd (budget_natMul hN2 (budget_natPow hP2 3)) (budget_natMul hN2 hP2))
      (budget_const (encB := encNat) 3)).of_enc_eq fun _ => rfl
  let hDep := budget_natAdd (budget_natMul (budget_const (encB := encNat) 8)
    (budget_berkLog hs)) (budget_const (encB := encNat) 2)
  let _ := hLog
  have hblk : ∀ L (p : Fin (PmaxFn L + 1)), hInner.block (L, p.val) =
      (berkDetBlock (min (effPrime p.val) (max (PmaxFn L) 2)) (sFn L) (DFn L)).padRight
        (W' := parBerkCopyW (PmaxFn L) (sFn L) (DFn L))
        (by rw [parBerkCopyW_eq]; exact berkDetWidth_mono_p (min_le_right _ _)) := fun L p => by
    have h0 : hInner.block (L, p.val) =
        (berkDetUniformBlock.block
          (min (effPrime p.val) (max (PmaxFn L) 2), sFn L, DFn L)).padRight
          (W' := parBerkCopyW (PmaxFn L) (sFn L) (DFn L))
          (by rw [parBerkCopyW_eq]; exact berkDetWidth_mono_p (min_le_right _ _)) := rfl
    rw [h0, berkDetUniformBlock_block]
  (UniformBlockSpec.parRep (encB := encNat) (fun L => PmaxFn L + 1)
    (fun L => parBerkCopyW (PmaxFn L) (sFn L) (DFn L))
    (fun L => 8 * berkLog (sFn L) + 2)
    (fun L => immStepFanIn (max (PmaxFn L) 2) (berkN2 (sFn L) (DFn L)))
    hInner
    (fun L p => by
      rw [hblk L p, LayeredBlock.padRight_depth]
      exact berkDetBlock_depth _ _ _)
    (fun L p => by
      rw [hblk L p, LayeredBlock.padRight_fanInBound]
      have h1 := berkDetBlock_fanInBound_le (p := min (effPrime p.val) (max (PmaxFn L) 2))
        (P := max (PmaxFn L) 2) (s := sFn L) (D := DFn L) (min_le_right _ _)
      have h2 : 1 ≤ immStepFanIn (max (PmaxFn L) 2) (berkN2 (sFn L) (DFn L)) := by
        dsimp only [immStepFanIn_eq]; omega
      omega)
    (budget_natSucc hPmax) hCopyW hDep hFan).shift carryFn hcarry

theorem parBerkUniform_depth {carryFn PmaxFn sFn DFn : ℕ → ℕ}
    (hcarry : ComputableInSpace carryFn encNat encNat (fun L => (encNat L).length))
    (hPmax : ComputableInSpace PmaxFn encNat encNat (fun L => (encNat L).length))
    (hs : ComputableInSpace sFn encNat encNat (fun L => (encNat L).length))
    (hD : ComputableInSpace DFn encNat encNat (fun L => (encNat L).length))
    (hLog : (fun L => berkLog (sFn L)) ≼ fun L => (encNat L).length) (L : ℕ) :
    ((parBerkUniform carryFn PmaxFn sFn DFn hcarry hPmax hs hD hLog).block L).depth =
      8 * berkLog (sFn L) + 2 := rfl

theorem parBerkUniform_fanIn {carryFn PmaxFn sFn DFn : ℕ → ℕ}
    (hcarry : ComputableInSpace carryFn encNat encNat (fun L => (encNat L).length))
    (hPmax : ComputableInSpace PmaxFn encNat encNat (fun L => (encNat L).length))
    (hs : ComputableInSpace sFn encNat encNat (fun L => (encNat L).length))
    (hD : ComputableInSpace DFn encNat encNat (fun L => (encNat L).length))
    (hLog : (fun L => berkLog (sFn L)) ≼ fun L => (encNat L).length) (L : ℕ) :
    ((parBerkUniform carryFn PmaxFn sFn DFn hcarry hPmax hs hD hLog).block L).fanInBound =
      max (immStepFanIn (max (PmaxFn L) 2) (berkN2 (sFn L) (DFn L))) 1 := rfl

theorem parBerkUniform_eval {carryFn PmaxFn sFn DFn : ℕ → ℕ}
    (hcarry : ComputableInSpace carryFn encNat encNat (fun L => (encNat L).length))
    (hPmax : ComputableInSpace PmaxFn encNat encNat (fun L => (encNat L).length))
    (hs : ComputableInSpace sFn encNat encNat (fun L => (encNat L).length))
    (hD : ComputableInSpace DFn encNat encNat (fun L => (encNat L).length))
    (hLog : (fun L => berkLog (sFn L)) ≼ fun L => (encNat L).length)
    (L : ℕ) (x : Fin (parBerkWidth (carryFn L) (PmaxFn L) (sFn L) (DFn L)) → Bool) :
    ((parBerkUniform carryFn PmaxFn sFn DFn hcarry hPmax hs hD hLog).block L).eval x =
      (parBerkBlock (carryFn L) (PmaxFn L) (sFn L) (DFn L)).eval x := by
  have heq : (parBerkUniform carryFn PmaxFn sFn DFn hcarry hPmax hs hD hLog).block L =
      parBerkBlock (carryFn L) (PmaxFn L) (sFn L) (DFn L) := by
    dsimp only [parBerkUniform, parBerkBlock, UniformBlockSpec.shift_block,
      UniformBlockSpec.parRep_block,
      UniformBlockSpec.padRight_block, UniformBlockSpec.comap_block]
    congr 1
    have hblk : ∀ p₁ p₂
        (h1 : berkDetWidth p₁ (sFn L) (DFn L) ≤ parBerkCopyW (PmaxFn L) (sFn L) (DFn L))
        (h2 : berkDetWidth p₂ (sFn L) (DFn L) ≤ parBerkCopyW (PmaxFn L) (sFn L) (DFn L)),
        p₁ = p₂ →
        (berkDetBlock p₁ (sFn L) (DFn L)).padRight h1 =
        (berkDetBlock p₂ (sFn L) (DFn L)).padRight h2 := by
      rintro p₁ _ h1 h2 rfl; rfl
    have hfn : (fun p : Fin (PmaxFn L + 1) =>
        (berkDetUniformBlock.block (min (effPrime p.val) (max (PmaxFn L) 2), sFn L, DFn L)).padRight
          (show berkDetWidth _ (sFn L) (DFn L) ≤ parBerkCopyW (PmaxFn L) (sFn L) (DFn L) from
            berkDetWidth_mono_p (min_le_right _ _))) =
        (fun p : Fin (PmaxFn L + 1) =>
          (berkDetBlock (effPrime p.val) (sFn L) (DFn L)).padRight
            (show berkDetWidth (effPrime p.val) (sFn L) (DFn L) ≤
                parBerkCopyW (PmaxFn L) (sFn L) (DFn L) from
              berkDetWidth_mono_p ((effPrime_le p.val).trans
                (max_le_max_right 2 (Nat.lt_succ_iff.mp p.isLt))))) := by
      funext p
      have hmin : min (effPrime p.val) (max (PmaxFn L) 2) = effPrime p.val :=
        min_eq_left ((effPrime_le p.val).trans (max_le_max_right 2 (Nat.lt_succ_iff.mp p.isLt)))
      rw [berkDetUniformBlock_block]
      exact hblk _ _ _ _ hmin
    have hpr : ∀ (f₁ f₂ : Fin (PmaxFn L + 1) →
          LayeredBlock (parBerkCopyW (PmaxFn L) (sFn L) (DFn L)))
        (hd₁ : ∀ i, (f₁ i).depth = 8 * berkLog (sFn L) + 2)
        (hd₂ : ∀ i, (f₂ i).depth = 8 * berkLog (sFn L) + 2)
        (hf₁ : ∀ i, (f₁ i).fanInBound ≤ immStepFanIn (max (PmaxFn L) 2) (berkN2 (sFn L) (DFn L)))
        (hf₂ : ∀ i, (f₂ i).fanInBound ≤ immStepFanIn (max (PmaxFn L) 2) (berkN2 (sFn L) (DFn L))),
        f₁ = f₂ →
        LayeredBlock.parRep f₁ hd₁
          (immStepFanIn (max (PmaxFn L) 2) (berkN2 (sFn L) (DFn L))) hf₁ =
        LayeredBlock.parRep f₂ hd₂
          (immStepFanIn (max (PmaxFn L) 2) (berkN2 (sFn L) (DFn L))) hf₂ := by
      intro f₁ f₂ hd₁ hd₂ hf₁ hf₂ hf; subst hf; rfl
    apply hpr
    exact hfn
  rw [heq]

end ParBerkDet

/-! ### 3. Parallel Berkowitz + Binomial Square Root (`parBerkDetSqrtBlock`) -/

section ParBerkDetSqrt

theorem binomSqrtWidth_mono_p {p₁ p₂ D : ℕ} (hp : p₁ ≤ p₂) :
    binomSqrtWidth p₁ D ≤ binomSqrtWidth p₂ D := by
  rw [binomSqrtWidth_eq, binomSqrtWidth_eq, sqrtWimm_eq, sqrtWimm_eq, immWidth_eq, immWidth_eq]
  have h1 : (p₁ + 1) ^ 2 ≤ (p₂ + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h2 := Nat.mul_le_mul_left (D + 1)
    (Nat.add_le_add_right (Nat.mul_le_mul_left (2 * 2 ^ sqrtLog D * (D + 1 + 1) ^ 3) h1) 1)
  omega

/-- Fan-in upper bound for `binomSqrtBlock p D` monotone in `p`. -/
@[expose] def binomSqrtFanInBound (P D : ℕ) : ℕ :=
  immStepFanIn P (D + 1) + (D + 1) * (P + 1) ^ 2 + 3 * D + 10

theorem binomSqrtFanInBound_eq (P D : ℕ) :
    binomSqrtFanInBound P D =
      immStepFanIn P (D + 1) + (D + 1) * (P + 1) ^ 2 + 3 * D + 10 := rfl

theorem binomSqrtBlock_fanInBound_le {p P D : ℕ} (hp : p ≤ P) :
    (binomSqrtBlock p D).fanInBound ≤ binomSqrtFanInBound P D := by
  dsimp only [binomSqrtBlock_eq, LayeredBlock.seq_fanInBound, LayeredBlock.oneLayer_fanInBound,
    LayeredBlock.shift_fanInBound, LayeredBlock.parRep_fanInBound]
  have himm := immStepFanIn_mono hp (le_refl (D + 1))
  have hsq : (D + 1) * p ^ 2 ≤ (D + 1) * (P + 1) ^ 2 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
  have hms : sqrtMsum p D ≤ (D + 1) * (P + 1) ^ 2 + 1 := by
    dsimp only [sqrtMsum_eq]
    have hp2 : p ≤ (P + 1) ^ 2 := by nlinarith
    have := Nat.mul_le_mul_left (D + 1) hp2
    omega
  unfold binomSqrtFanInBound
  omega

/-- Per-copy padded width for parallel Berkowitz + Binomial Square Root. -/
@[expose] def parSqrtCopyW (Pmax s D : ℕ) : ℕ :=
  max (berkDetWidth (max Pmax 2) s (3 * D)) (binomSqrtWidth (max Pmax 2) D)

theorem parSqrtCopyW_eq (Pmax s D : ℕ) :
    parSqrtCopyW Pmax s D =
      max (berkDetWidth (max Pmax 2) s (3 * D)) (binomSqrtWidth (max Pmax 2) D) := rfl

/-- Total width `carry + (Pmax + 1) * parSqrtCopyW Pmax s D`. -/
@[expose] def parSqrtWidth (carry Pmax s D : ℕ) : ℕ :=
  carry + (Pmax + 1) * parSqrtCopyW Pmax s D

theorem parSqrtWidth_eq (carry Pmax s D : ℕ) :
    parSqrtWidth carry Pmax s D = carry + (Pmax + 1) * parSqrtCopyW Pmax s D := rfl

/-- Routing layer mapping `berkDetOutWire p s (3 * D) (dst / p) (dst % p)` to `dst`
(`dst < (3 * D + 1) * p`) so `binomSqrtBlock p D` reads `EncodesPolyVec` directly. -/
@[expose] def berkToSqrtSrc (p s D dst : ℕ) : Option ℕ :=
  if p < 2 then none
  else if dst < (3 * D + 1) * p then
    some (berkDetOutWire p s (3 * D) (dst / p) (dst % p))
  else none

/-- Single-prime copy: `berkDetBlock p s (3 * D)` -> `berkToSqrtSrc` -> `binomSqrtBlock p D`,
all padded to `parSqrtCopyW Pmax s D`. -/
@[expose] def parSqrtSingleBlock (Pmax p s D : ℕ) (hp : p ≤ max Pmax 2) :
    LayeredBlock (parSqrtCopyW Pmax s D) :=
  let W := parSqrtCopyW Pmax s D
  let b1 : LayeredBlock W := (berkDetBlock p s (3 * D)).padRight
    ((berkDetWidth_mono_p hp).trans (le_max_left _ _))
  let b2 : LayeredBlock W := LayeredBlock.routeLayer W (berkToSqrtSrc p s D) (fun _ => false)
  let b3 : LayeredBlock W := (binomSqrtBlock p D).padRight
    ((binomSqrtWidth_mono_p hp).trans (le_max_right _ _))
  (b1.seq b2).seq b3

theorem parSqrtSingleBlock_depth (Pmax p s D : ℕ) (hp : p ≤ max Pmax 2) :
    (parSqrtSingleBlock Pmax p s D hp).depth = 8 * berkLog s + 4 * sqrtLog D + 12 := by
  unfold parSqrtSingleBlock
  have hd1 := berkDetBlock_depth p s (3 * D)
  have hd3 := binomSqrtBlock_depth p D
  dsimp only [LayeredBlock.seq_depth, LayeredBlock.padRight_depth, LayeredBlock.routeLayer_depth]
  omega

/-- Combined fan-in bound for `parSqrtSingleBlock`. -/
@[expose] def parSqrtFanInBound (Pmax s D : ℕ) : ℕ :=
  immStepFanIn (max Pmax 2) (berkN2 s (3 * D)) + binomSqrtFanInBound (max Pmax 2) D

theorem parSqrtFanInBound_eq (Pmax s D : ℕ) :
    parSqrtFanInBound Pmax s D =
      immStepFanIn (max Pmax 2) (berkN2 s (3 * D)) + binomSqrtFanInBound (max Pmax 2) D := rfl

theorem parSqrtSingleBlock_fanInBound_le (Pmax p s D : ℕ) (hp : p ≤ max Pmax 2) :
    (parSqrtSingleBlock Pmax p s D hp).fanInBound ≤ parSqrtFanInBound Pmax s D := by
  unfold parSqrtSingleBlock
  dsimp only [LayeredBlock.seq_fanInBound, LayeredBlock.padRight_fanInBound,
    LayeredBlock.routeLayer_fanInBound]
  have h1 := berkDetBlock_fanInBound_le (s := s) (D := 3 * D) hp
  have h3 := binomSqrtBlock_fanInBound_le (D := D) hp
  unfold parSqrtFanInBound binomSqrtFanInBound at *
  omega

/-- Parallel Berkowitz + Binomial Square Root block across all `p ≤ Pmax`, shifted past `carry`. -/
@[expose] def parBerkDetSqrtBlock (carry Pmax s D : ℕ) :
    LayeredBlock (parSqrtWidth carry Pmax s D) :=
  (LayeredBlock.parRep (K := Pmax + 1) (W := parSqrtCopyW Pmax s D)
    (D := 8 * berkLog s + 4 * sqrtLog D + 12)
    (fun p => parSqrtSingleBlock Pmax (effPrime p.val) s D
      ((effPrime_le p.val).trans (max_le_max_right 2 (Nat.lt_succ_iff.mp p.isLt))))
    (fun p => parSqrtSingleBlock_depth Pmax (effPrime p.val) s D _)
    (parSqrtFanInBound Pmax s D)
    (fun p => parSqrtSingleBlock_fanInBound_le Pmax (effPrime p.val) s D _)).shift carry

theorem parBerkDetSqrtBlock_depth (carry Pmax s D : ℕ) :
    (parBerkDetSqrtBlock carry Pmax s D).depth = 8 * berkLog s + 4 * sqrtLog D + 12 := rfl

theorem parBerkDetSqrtBlock_eval_carry {carry Pmax s D : ℕ}
    (x : Fin (parSqrtWidth carry Pmax s D) → Bool) (i : Fin carry) :
    (parBerkDetSqrtBlock carry Pmax s D).eval x ⟨i.val, by unfold parSqrtWidth; omega⟩ =
      x ⟨i.val, by unfold parSqrtWidth; omega⟩ := by
  dsimp only [parBerkDetSqrtBlock, parSqrtWidth] at x ⊢
  rw [LayeredBlock.eval_shift]
  simp [i.isLt]

theorem parBerkDetSqrtBlock_eval {carry Pmax s D p : ℕ} [Fact p.Prime]
    (hp_le : p ≤ Pmax) (hpD : 2 * D < p) (hs : 0 < s) (hs_even : Even s)
    (A : Matrix (Fin s) (Fin s) (ZMod p)[X]) (f : (ZMod p)[X]) (hsq : f ^ 2 = A.det)
    (x : Fin (parSqrtWidth carry Pmax s D) → Bool)
    (hx : EncodesPolyMat (D := 3 * D) A (fun w : Fin (berkDetWidth p s (3 * D)) =>
      x ⟨carry + p * parSqrtCopyW Pmax s D + w.val, by
        unfold parSqrtWidth
        have hle : berkDetWidth p s (3 * D) ≤ parSqrtCopyW Pmax s D :=
          (berkDetWidth_mono_p (hp_le.trans (le_max_left Pmax 2))).trans (le_max_left _ _)
        have hw : w.val < parSqrtCopyW Pmax s D := lt_of_lt_of_le w.isLt hle
        have h1 := LayeredBlock.mul_add_lt_mul (K := Pmax + 1) (W := parSqrtCopyW Pmax s D)
          (Nat.lt_succ_of_le hp_le) hw
        omega⟩))
    (k : Fin (D + 1)) :
    (parBerkDetSqrtBlock carry Pmax s D).eval x ⟨carry + p * parSqrtCopyW Pmax s D + k.val, by
      unfold parSqrtWidth
      have hsq_le : binomSqrtWidth p D ≤ parSqrtCopyW Pmax s D :=
        (binomSqrtWidth_mono_p (hp_le.trans (le_max_left Pmax 2))).trans (le_max_right _ _)
      have hk : k.val < parSqrtCopyW Pmax s D :=
        lt_of_lt_of_le (by dsimp only [binomSqrtWidth_eq]; omega) hsq_le
      have h1 := LayeredBlock.mul_add_lt_mul (K := Pmax + 1) (W := parSqrtCopyW Pmax s D)
        (Nat.lt_succ_of_le hp_le) hk
      omega⟩ = decide (f.coeff k.val ≠ 0) := by
  have hpr : p.Prime := Fact.out
  have hp0 : 0 < p := hpr.pos
  have hp2 : 2 ≤ p := hpr.two_le
  have hep : effPrime p = p := effPrime_of_prime hpr
  have hbk_le : berkDetWidth p s (3 * D) ≤ parSqrtCopyW Pmax s D :=
    (berkDetWidth_mono_p (hp_le.trans (le_max_left Pmax 2))).trans (le_max_left _ _)
  have hsq_le : binomSqrtWidth p D ≤ parSqrtCopyW Pmax s D :=
    (binomSqrtWidth_mono_p (hp_le.trans (le_max_left Pmax 2))).trans (le_max_right _ _)
  have hk_sq : k.val < binomSqrtWidth p D := by dsimp only [binomSqrtWidth_eq]; omega
  have hk_copy : k.val < parSqrtCopyW Pmax s D := lt_of_lt_of_le hk_sq hsq_le
  have hlt_tot : p * parSqrtCopyW Pmax s D + k.val < (Pmax + 1) * parSqrtCopyW Pmax s D :=
    LayeredBlock.mul_add_lt_mul (Nat.lt_succ_of_le hp_le) hk_copy
  let x' : Fin (carry + (Pmax + 1) * parSqrtCopyW Pmax s D) → Bool := x
  have heq_x : (parBerkDetSqrtBlock carry Pmax s D).eval x
      ⟨carry + p * parSqrtCopyW Pmax s D + k.val, by unfold parSqrtWidth; omega⟩ =
      (LayeredBlock.shift carry (LayeredBlock.parRep (K := Pmax + 1) (W := parSqrtCopyW Pmax s D)
        (D := 8 * berkLog s + 4 * sqrtLog D + 12)
        (fun q => parSqrtSingleBlock Pmax (effPrime q.val) s D
          ((effPrime_le q.val).trans (max_le_max_right 2 (Nat.lt_succ_iff.mp q.isLt))))
        (fun q => parSqrtSingleBlock_depth Pmax (effPrime q.val) s D _)
        (parSqrtFanInBound Pmax s D)
        (fun q => parSqrtSingleBlock_fanInBound_le Pmax (effPrime q.val) s D _))).eval x'
        ⟨carry + p * parSqrtCopyW Pmax s D + k.val, by omega⟩ := rfl
  rw [heq_x, LayeredBlock.eval_shift]
  have hge : ¬ carry + p * parSqrtCopyW Pmax s D + k.val < carry := by omega
  rw [dite_eq_right hge]
  have hsub : carry + p * parSqrtCopyW Pmax s D + k.val - carry =
      p * parSqrtCopyW Pmax s D + k.val := by omega
  have hidx : (⟨carry + p * parSqrtCopyW Pmax s D + k.val - carry, by omega⟩ :
      Fin ((Pmax + 1) * parSqrtCopyW Pmax s D)) =
      ⟨p * parSqrtCopyW Pmax s D + k.val, hlt_tot⟩ := Fin.ext hsub
  rw [hidx, LayeredBlock.eval_parRep _ _ _ _ _ ⟨p, Nat.lt_succ_of_le hp_le⟩ ⟨k.val, hk_copy⟩]
  have hsingle : parSqrtSingleBlock Pmax (effPrime p) s D
      ((effPrime_le p).trans (max_le_max_right 2 hp_le)) =
      parSqrtSingleBlock Pmax p s D (hp_le.trans (le_max_left Pmax 2)) := by
    simp only [hep]
  rw [hsingle]
  unfold parSqrtSingleBlock
  simp only [LayeredBlock.eval_seq]
  rw [LayeredBlock.eval_padRight, dite_eq_left hk_sq]
  refine binomSqrtBlock_eval hpD hsq _ ?_ k
  intro m c hm
  dsimp only
  rw [LayeredBlock.eval_routeLayer]
  have hlt_wp : m.val * p + c.val < (3 * D + 1) * p := by nlinarith only [m.isLt, c.isLt]
  unfold berkToSqrtSrc
  simp only [show ¬ p < 2 by omega, hlt_wp, ↓reduceIte, mul_add_div_right hp0 c.isLt,
    mul_add_mod_right c.isLt]
  have hout_lt : berkDetOutWire p s (3 * D) m.val c.val < berkDetWidth p s (3 * D) :=
    berkDetOutWire_lt_width m.isLt c.isLt
  have hout_copy : berkDetOutWire p s (3 * D) m.val c.val < parSqrtCopyW Pmax s D :=
    lt_of_lt_of_le hout_lt hbk_le
  rw [dite_eq_left hout_copy, LayeredBlock.eval_padRight, dite_eq_left hout_lt]
  have hfun : (fun i : Fin (berkDetWidth p s (3 * D)) =>
      x' ⟨carry + (p * parSqrtCopyW Pmax s D + i.val), by
        have h1 := LayeredBlock.mul_add_lt_mul (K := Pmax + 1) (W := parSqrtCopyW Pmax s D)
          (Nat.lt_succ_of_le hp_le) (lt_of_lt_of_le i.isLt hbk_le)
        omega⟩) =
      (fun i : Fin (berkDetWidth p s (3 * D)) =>
        x ⟨carry + p * parSqrtCopyW Pmax s D + i.val, by
          unfold parSqrtWidth
          have h1 := LayeredBlock.mul_add_lt_mul (K := Pmax + 1) (W := parSqrtCopyW Pmax s D)
            (Nat.lt_succ_of_le hp_le) (lt_of_lt_of_le i.isLt hbk_le)
          omega⟩) := by
    funext i; dsimp only [x']; congr 1; exact Fin.ext (by dsimp; omega)
  rw [hfun, berkDetBlock_eval hp2 hs A _ hx m c, hs_even.neg_one_pow, one_mul]

/-- Logspace-uniform `UniformBlockSpec` for `parBerkDetSqrtBlock`. -/
@[expose] def parBerkDetSqrtUniform (carryFn PmaxFn sFn DFn : ℕ → ℕ)
    (hcarry : ComputableInSpace carryFn encNat encNat (fun L => (encNat L).length))
    (hPmax : ComputableInSpace PmaxFn encNat encNat (fun L => (encNat L).length))
    (hs : ComputableInSpace sFn encNat encNat (fun L => (encNat L).length))
    (hD : ComputableInSpace DFn encNat encNat (fun L => (encNat L).length)) :
    UniformBlockSpec encNat (fun L => parSqrtWidth (carryFn L) (PmaxFn L) (sFn L) (DFn L)) :=
  let hL := fst encNat encNat
  let hp := snd encNat encNat
  let hPmaxL := budget_comp_linear hPmax hL
  let hP2L := budget_natMax hPmaxL (budget_const (encB := encNat) 2)
  let hsL := budget_comp_linear hs hL
  let hDL := budget_comp_linear hD hL
  let h3DL := budget_natMul (budget_const (encB := encNat) 3) hDL
  let hClamp := budget_natMin (budget_effPrime hp) hP2L
  let hCopyW_pair : ComputableInSpace (fun q : ℕ × ℕ => parSqrtCopyW (PmaxFn q.1) (sFn q.1)
      (DFn q.1)) (encPair encNat encNat) encNat (fun q => (encPair encNat encNat q).length) :=
    (budget_natMax
      (budget_comp_linear (f := fun q : ℕ × ℕ => (max (PmaxFn q.1) 2, sFn q.1, 3 * DFn q.1))
        berkParam_Wtot_inSpace (budget_prod hP2L (budget_prod hsL h3DL)))
      (budget_comp_linear (f := fun q : ℕ × ℕ => (max (PmaxFn q.1) 2, DFn q.1))
        sq_hWtot_inSpace (budget_prod hP2L hDL))).of_enc_eq fun _ => rfl
  have hMap1 : ComputableInSpace (fun q : ℕ × ℕ => (min (effPrime q.2) (max (PmaxFn q.1) 2),
      sFn q.1, 3 * DFn q.1)) (encPair encNat encNat) encParam3
      (fun q => (encPair encNat encNat q).length) :=
    to_encParam3 (budget_prod hClamp (budget_prod hsL h3DL))
  let hB1 : UniformBlockSpec (encPair encNat encNat)
      (fun q => parSqrtCopyW (PmaxFn q.1) (sFn q.1) (DFn q.1)) :=
    (berkDetUniformBlock.comap _ hMap1).padRight
      (fun q => parSqrtCopyW (PmaxFn q.1) (sFn q.1) (DFn q.1))
      (fun q => (berkDetWidth_mono_p (min_le_right _ _)).trans (le_max_left _ _))
      hCopyW_pair
  let hB2 : UniformBlockSpec (encPair encNat encNat)
      (fun q => parSqrtCopyW (PmaxFn q.1) (sFn q.1) (DFn q.1)) :=
    UniformBlockSpec.routeLayer (encB := encPair encNat encNat)
      (fun q => parSqrtCopyW (PmaxFn q.1) (sFn q.1) (DFn q.1))
      (fun q dst => berkToSqrtSrc (min (effPrime q.2) (max (PmaxFn q.1) 2)) (sFn q.1) (DFn q.1)
        dst)
      (fun _ _ => false)
      hCopyW_pair
      (by
        have hq := fst (encPair encNat encNat) encNat
        have hdst := snd (encPair encNat encNat) encNat
        have hp' := budget_comp_linear hClamp hq
        have hs' := budget_comp_linear hsL hq
        have hD' := budget_comp_linear hDL hq
        have h3D' := budget_natMul (budget_const (encB := encNat) 3) hD'
        have h3D1 := budget_natSucc h3D'
        have hN2 := budget_natMul (budget_natSucc hs') h3D1
        have hd := budget_natDiv hdst hp'; have hc := budget_natMod hdst hp'
        have hrow := budget_natAdd (budget_natMul hs' h3D1) hd
        have hout := budget_natAdd (budget_natMul (budget_natMul hrow hN2) hp') hc
        have hnone : ComputableInSpace (fun _ : (ℕ × ℕ) × ℕ => (none : Option ℕ))
            (encPair (encPair encNat encNat) encNat) (encOption encNat)
            (fun x => (encPair (encPair encNat encNat) encNat x).length) :=
          budget_const (encB := encOption encNat) none
        have hfull := budget_ite (budget_natLt hp' (budget_const (encB := encNat) 2)) hnone
          (budget_ite (budget_natLt hdst (budget_natMul h3D1 hp')) (budget_optionSome hout) hnone)
        refine hfull.of_enc_eq fun x => congrArg (encOption encNat) ?_
        unfold berkToSqrtSrc; dsimp only [berkDetOutWire_eq, zmodMatWire_eq, berkN2_eq]
        simp only [decide_eq_true_eq, zero_mul, zero_add, add_zero])
      (budget_const (encB := encBool) false)
  have hMap3 : ComputableInSpace (fun q : ℕ × ℕ => (min (effPrime q.2) (max (PmaxFn q.1) 2),
      DFn q.1)) (encPair encNat encNat) encParam2
      (fun q => (encPair encNat encNat q).length) :=
    to_encParam2 (budget_prod hClamp hDL)
  let hB3 : UniformBlockSpec (encPair encNat encNat)
      (fun q => parSqrtCopyW (PmaxFn q.1) (sFn q.1) (DFn q.1)) :=
    (binomSqrtUniformBlock.comap _ hMap3).padRight
      (fun q => parSqrtCopyW (PmaxFn q.1) (sFn q.1) (DFn q.1))
      (fun q => (binomSqrtWidth_mono_p (min_le_right _ _)).trans (le_max_right _ _))
      hCopyW_pair
  let hInner := (hB1.seq hB2).seq hB3
  let hP2 := budget_natMax hPmax (budget_const (encB := encNat) 2)
  let h3D := budget_natMul (budget_const (encB := encNat) 3) hD
  let hCopyW : ComputableInSpace (fun L => parSqrtCopyW (PmaxFn L) (sFn L) (DFn L))
      encNat encNat (fun L => (encNat L).length) :=
    (budget_natMax
      (budget_comp_linear (f := fun L : ℕ => (max (PmaxFn L) 2, sFn L, 3 * DFn L))
        berkParam_Wtot_inSpace (budget_prod hP2 (budget_prod hs h3D)))
      (budget_comp_linear (f := fun L : ℕ => (max (PmaxFn L) 2, DFn L))
        sq_hWtot_inSpace (budget_prod hP2 hD))).of_enc_eq fun _ => rfl
  let hDep := budget_natAdd
    (budget_natAdd
      (budget_natMul (budget_const (encB := encNat) 8) (budget_berkLog hs))
      (budget_natMul (budget_const (encB := encNat) 4)
        (budget_natSucc (budget_natLog2 (budget_natSucc hD)))))
    (budget_const (encB := encNat) 12)
  let hN2 := budget_natMul (budget_natSucc hs) (budget_natSucc h3D)
  let hD1 := budget_natSucc hD
  let hFan := budget_natAdd
    (budget_natAdd
      (budget_natAdd (budget_natMul hN2 (budget_natPow hP2 3)) (budget_natMul hN2 hP2))
      (budget_const (encB := encNat) 3))
    (budget_natAdd
      (budget_natAdd
        (budget_natAdd
          (budget_natAdd
            (budget_natAdd (budget_natMul hD1 (budget_natPow hP2 3)) (budget_natMul hD1 hP2))
            (budget_const (encB := encNat) 3))
          (budget_natMul hD1 (budget_natPow (budget_natSucc hP2) 2)))
        h3D)
      (budget_const (encB := encNat) 10))
  have hblk : ∀ L (p : Fin (PmaxFn L + 1)), hInner.block (L, p.val) =
      parSqrtSingleBlock (PmaxFn L) (min (effPrime p.val) (max (PmaxFn L) 2)) (sFn L) (DFn L)
        (min_le_right _ _) := fun L p => by
    have h1a : hB1.block (L, p.val) =
        (berkDetUniformBlock.block
          (min (effPrime p.val) (max (PmaxFn L) 2), sFn L, 3 * DFn L)).padRight
          (W' := parSqrtCopyW (PmaxFn L) (sFn L) (DFn L))
          ((berkDetWidth_mono_p (min_le_right _ _)).trans (le_max_left _ _)) := rfl
    have h2a : hB2.block (L, p.val) =
        LayeredBlock.routeLayer (parSqrtCopyW (PmaxFn L) (sFn L) (DFn L))
          (fun dst => berkToSqrtSrc (min (effPrime p.val) (max (PmaxFn L) 2))
            (sFn L) (DFn L) dst)
          (fun _ => false) := rfl
    have h3a : hB3.block (L, p.val) =
        (binomSqrtUniformBlock.block
          (min (effPrime p.val) (max (PmaxFn L) 2), DFn L)).padRight
          (W' := parSqrtCopyW (PmaxFn L) (sFn L) (DFn L))
          ((binomSqrtWidth_mono_p (min_le_right _ _)).trans (le_max_right _ _)) := rfl
    have hseq : hInner.block (L, p.val) =
        ((hB1.block (L, p.val)).seq (hB2.block (L, p.val))).seq (hB3.block (L, p.val)) := rfl
    rw [hseq, h1a, h2a, h3a, berkDetUniformBlock_block, binomSqrtUniformBlock_block]
    rfl
  (UniformBlockSpec.parRep (encB := encNat) (fun L => PmaxFn L + 1)
    (fun L => parSqrtCopyW (PmaxFn L) (sFn L) (DFn L))
    (fun L => 8 * berkLog (sFn L) + 4 * sqrtLog (DFn L) + 12)
    (fun L => parSqrtFanInBound (PmaxFn L) (sFn L) (DFn L))
    hInner
    (fun L p => by
      rw [hblk L p]
      exact parSqrtSingleBlock_depth (PmaxFn L) _ (sFn L) (DFn L) (min_le_right _ _))
    (fun L p => by
      rw [hblk L p]
      exact parSqrtSingleBlock_fanInBound_le (PmaxFn L) _ (sFn L) (DFn L) (min_le_right _ _))
    (budget_natSucc hPmax) hCopyW hDep hFan).shift carryFn hcarry

theorem parBerkDetSqrtUniform_eval {carryFn PmaxFn sFn DFn : ℕ → ℕ}
    (hcarry : ComputableInSpace carryFn encNat encNat (fun L => (encNat L).length))
    (hPmax : ComputableInSpace PmaxFn encNat encNat (fun L => (encNat L).length))
    (hs : ComputableInSpace sFn encNat encNat (fun L => (encNat L).length))
    (hD : ComputableInSpace DFn encNat encNat (fun L => (encNat L).length))
    (L : ℕ) (x : Fin (parSqrtWidth (carryFn L) (PmaxFn L) (sFn L) (DFn L)) → Bool) :
    ((parBerkDetSqrtUniform carryFn PmaxFn sFn DFn hcarry hPmax hs hD).block L).eval x =
      (parBerkDetSqrtBlock (carryFn L) (PmaxFn L) (sFn L) (DFn L)).eval x := by
  have heq : (parBerkDetSqrtUniform carryFn PmaxFn sFn DFn hcarry hPmax hs hD).block L =
      parBerkDetSqrtBlock (carryFn L) (PmaxFn L) (sFn L) (DFn L) := by
    change LayeredBlock.shift (carryFn L) (LayeredBlock.parRep _ _ _ _) =
      LayeredBlock.shift (carryFn L) (LayeredBlock.parRep _ _ _ _)
    apply congrArg (LayeredBlock.shift (carryFn L))
    have hpr : ∀ (f₁ f₂ : Fin (PmaxFn L + 1) →
          LayeredBlock (parSqrtCopyW (PmaxFn L) (sFn L) (DFn L)))
        (hd₁ : ∀ i, (f₁ i).depth = 8 * berkLog (sFn L) + 4 * sqrtLog (DFn L) + 12)
        (hd₂ : ∀ i, (f₂ i).depth = 8 * berkLog (sFn L) + 4 * sqrtLog (DFn L) + 12)
        (hf₁ : ∀ i, (f₁ i).fanInBound ≤ parSqrtFanInBound (PmaxFn L) (sFn L) (DFn L))
        (hf₂ : ∀ i, (f₂ i).fanInBound ≤ parSqrtFanInBound (PmaxFn L) (sFn L) (DFn L)),
        f₁ = f₂ →
        LayeredBlock.parRep f₁ hd₁ (parSqrtFanInBound (PmaxFn L) (sFn L) (DFn L)) hf₁ =
        LayeredBlock.parRep f₂ hd₂ (parSqrtFanInBound (PmaxFn L) (sFn L) (DFn L)) hf₂ := by
      intro f₁ f₂ hd₁ hd₂ hf₁ hf₂ hf; subst hf; rfl
    apply hpr
    funext p
    have hmin : min (effPrime p.val) (max (PmaxFn L) 2) = effPrime p.val :=
      min_eq_left ((effPrime_le p.val).trans (max_le_max_right 2 (Nat.lt_succ_iff.mp p.isLt)))
    have h1 : ∀ p₁ p₂ (h1 : berkDetWidth p₁ (sFn L) (3 * DFn L) ≤
          parSqrtCopyW (PmaxFn L) (sFn L) (DFn L))
        (h2 : berkDetWidth p₂ (sFn L) (3 * DFn L) ≤ parSqrtCopyW (PmaxFn L) (sFn L) (DFn L)),
        p₁ = p₂ →
        (berkDetBlock p₁ (sFn L) (3 * DFn L)).padRight h1 =
        (berkDetBlock p₂ (sFn L) (3 * DFn L)).padRight h2 := by
      rintro p₁ _ h1 h2 rfl; rfl
    have h3 : ∀ p₁ p₂ (h1 : binomSqrtWidth p₁ (DFn L) ≤
          parSqrtCopyW (PmaxFn L) (sFn L) (DFn L))
        (h2 : binomSqrtWidth p₂ (DFn L) ≤ parSqrtCopyW (PmaxFn L) (sFn L) (DFn L)),
        p₁ = p₂ →
        (binomSqrtBlock p₁ (DFn L)).padRight h1 =
        (binomSqrtBlock p₂ (DFn L)).padRight h2 := by
      rintro p₁ _ h1 h2 rfl; rfl
    have hseq : ∀ {W : ℕ} {a₁ a₂ b₁ b₂ : LayeredBlock W},
        a₁ = a₂ → b₁ = b₂ → a₁.seq b₁ = a₂.seq b₂ := by
      rintro W a _ b _ rfl rfl; rfl
    have hone : ∀ {W : ℕ} {ww₁ ww₂ : Fin W → Fin W → ℕ} {th₁ th₂ : Fin W → ℕ}
        {neg : Fin W → Bool} {fb : ℕ}
        {h₁ : ∀ dst, (∑ src : Fin W, ww₁ dst src) ≤ fb}
        {h₂ : ∀ dst, (∑ src : Fin W, ww₂ dst src) ≤ fb},
        ww₁ = ww₂ → th₁ = th₂ →
        LayeredBlock.oneLayer ww₁ th₁ neg fb h₁ = LayeredBlock.oneLayer ww₂ th₂ neg fb h₂ := by
      rintro W ww _ th _ neg fb h₁ h₂ rfl rfl; rfl
    dsimp only [UniformBlockSpec.seq_block, UniformBlockSpec.padRight_block,
      UniformBlockSpec.comap_block, UniformBlockSpec.routeLayer_block]
    rw [berkDetUniformBlock_block, binomSqrtUniformBlock_block]
    unfold parSqrtSingleBlock; dsimp only [LayeredBlock.routeLayer_eq]
    refine hseq (hseq (h1 _ _ _ _ hmin) ?_) (h3 _ _ _ _ hmin)
    exact hone (funext fun dst => funext fun src => by rw [hmin])
      (funext fun dst => by rw [hmin])
  rw [heq]

end ParBerkDetSqrt

/-! ### 4. Input Literal Expansion (`litExpandBlock`) & Polynomial Bounds -/

section LitExpandAndPoly

/-- Wire weight for 1-layer literal expansion (`2 * k ↦ x[k]`, `2 * k + 1 ↦ !x[k]` for `k < L`). -/
@[expose] def litExpandWW (L dst src : ℕ) : ℕ :=
  if dst < 2 * L ∧ src = dst / 2 then 1 else 0

/-- Negation bit for 1-layer literal expansion. -/
@[expose] def litExpandNeg (L dst : ℕ) : Bool :=
  decide (dst < 2 * L ∧ dst % 2 = 1)

theorem litExpand_fanIn {W : ℕ} (L : ℕ) (dst : Fin W) :
    (∑ src : Fin W, litExpandWW L dst.val src.val) ≤ 1 := by
  unfold litExpandWW
  by_cases h1 : dst.val < 2 * L
  · by_cases h2 : dst.val / 2 < W
    · rw [Finset.sum_eq_single ⟨dst.val / 2, h2⟩]
      · simp [h1]
      · intro src _ hne
        have : src.val ≠ dst.val / 2 := fun h => hne (Fin.ext h)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hz : ∀ src : Fin W, ¬ (dst.val < 2 * L ∧ src.val = dst.val / 2) := fun src hc => by
        have := src.isLt; omega
      simp [hz]
  · simp [h1]

/-- 1-layer block expanding input wires `0 .. L - 1` into literal pairs `(x[k], !x[k])` on
wires `0 .. 2 * L - 1`. -/
@[expose] def litExpandBlock (L W : ℕ) : LayeredBlock W :=
  LayeredBlock.oneLayer (fun dst src => litExpandWW L dst.val src.val)
    (fun _ => 1) (fun dst => litExpandNeg L dst.val) 1 (litExpand_fanIn L)

theorem litExpandBlock_eval_pos {L W k : ℕ} (hk : k < L) (h2 : 2 * k < W) (hW : k < W)
    (x : Fin W → Bool) :
    (litExpandBlock L W).eval x ⟨2 * k, h2⟩ = x ⟨k, hW⟩ := by
  unfold litExpandBlock
  rw [LayeredBlock.eval_oneLayer]
  unfold litExpandWW litExpandNeg
  have hlt : 2 * k < 2 * L := by omega
  have hev : ¬ (2 * k % 2 = 1) := by omega
  have hdiv : 2 * k / 2 = k := by omega
  simp only [hlt, hev, and_false, decide_false, Bool.false_xor, hdiv, true_and]
  rw [Finset.sum_eq_single ⟨k, hW⟩]
  · cases x ⟨k, hW⟩ <;> simp
  · intro src _ hne
    have : src.val ≠ k := fun h => hne (Fin.ext h)
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem litExpandBlock_eval_neg {L W k : ℕ} (hk : k < L) (h2 : 2 * k + 1 < W) (hW : k < W)
    (x : Fin W → Bool) :
    (litExpandBlock L W).eval x ⟨2 * k + 1, h2⟩ = !(x ⟨k, hW⟩) := by
  unfold litExpandBlock
  rw [LayeredBlock.eval_oneLayer]
  unfold litExpandWW litExpandNeg
  have hlt : 2 * k + 1 < 2 * L := by omega
  have hodd : (2 * k + 1) % 2 = 1 := by omega
  have hdiv : (2 * k + 1) / 2 = k := by omega
  simp only [hlt, hodd, and_self, decide_true, Bool.true_xor, hdiv, true_and]
  rw [Finset.sum_eq_single ⟨k, hW⟩]
  · cases x ⟨k, hW⟩ <;> simp
  · intro src _ hne
    have : src.val ≠ k := fun h => hne (Fin.ext h)
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Logspace-uniform `UniformBlockSpec` for `litExpandBlock`. -/
@[expose] def litExpandUniform (WFn : ℕ → ℕ)
    (hW : ComputableInSpace WFn encNat encNat (fun L => (encNat L).length)) :
    UniformBlockSpec encNat WFn :=
  UniformBlockSpec.oneLayer (encB := encNat) WFn litExpandWW (fun _ _ => 1) litExpandNeg
    (fun _ => 1) (fun L => litExpand_fanIn L) hW (budget_const (encB := encNat) 1)
    (by
      have hL := fst encNat (encPair encNat encNat)
      have hdst := budget_comp_linear (fst encNat encNat) (snd encNat (encPair encNat encNat))
      have hsrc := budget_comp_linear (snd encNat encNat) (snd encNat (encPair encNat encNat))
      have hcond := budget_boolAnd
        (budget_natLt hdst (budget_natMul (budget_const (encB := encNat) 2) hL))
        (budget_natEq hsrc (budget_natDiv hdst (budget_const (encB := encNat) 2)))
      refine (budget_ite hcond (budget_const (encB := encNat) 1)
        (budget_const (encB := encNat) 0)).of_enc_eq fun x => congrArg encNat ?_
      unfold litExpandWW; simp only [Bool.and_eq_true, decide_eq_true_eq])
    (budget_const (encB := encNat) 1)
    (by
      have hL := fst encNat encNat; have hdst := snd encNat encNat
      have hfull := budget_boolAnd
        (budget_natLt hdst (budget_natMul (budget_const (encB := encNat) 2) hL))
        (budget_natEq (budget_natMod hdst (budget_const (encB := encNat) 2))
          (budget_const (encB := encNat) 1))
      refine hfull.of_enc_eq fun x => congrArg encBool ?_
      by_cases h1 : x.2 < 2 * x.1 <;> by_cases h2 : x.2 % 2 = 1 <;> simp [litExpandNeg, h1, h2])

/-- Upper bound `2 ^ (Nat.log2 (k + 1) + 1) ≤ 2 * (k + 1)`. -/
theorem litExpandUniform_depth (WFn : ℕ → ℕ)
    (hW : ComputableInSpace WFn encNat encNat (fun L => (encNat L).length)) (L : ℕ) :
    ((litExpandUniform WFn hW).block L).depth = 1 := rfl

theorem litExpandUniform_fanIn (WFn : ℕ → ℕ)
    (hW : ComputableInSpace WFn encNat encNat (fun L => (encNat L).length)) (L : ℕ) :
    ((litExpandUniform WFn hW).block L).fanInBound = 1 := rfl

theorem two_pow_log2_succ_le (k : ℕ) : 2 ^ (Nat.log2 (k + 1) + 1) ≤ 2 * (k + 1) := by
  rw [pow_succ']
  exact Nat.mul_le_mul_left 2 (Nat.log2_self_le (Nat.succ_ne_zero k))

/-- Upper bound `2 ^ srchBFn m bIn ≤ 64 * (m + 1)^3 * 2^bIn`. -/
theorem two_pow_srchBFn_le (m bIn : ℕ) :
    2 ^ srchBFn m bIn ≤ 64 * (m + 1) ^ 3 * 2 ^ bIn := by
  have h1 : srchBFn m bIn = srchBIdx m * 3 + bIn + 3 := by
    dsimp only [srchBFn_eq, srchEHi_eq, srchBShift_eq, srchBCat_eq]; omega
  rw [h1, pow_add, pow_add, pow_mul]
  have h2 : 2 ^ srchBIdx m ≤ 2 * (m + 1) := two_pow_log2_succ_le m
  have h3 : (2 ^ srchBIdx m) ^ 3 ≤ (2 * (m + 1)) ^ 3 := Nat.pow_le_pow_left h2 3
  have h4 : (2 * (m + 1)) ^ 3 = 8 * (m + 1) ^ 3 := by ring
  rw [h4] at h3
  have h5 : (2 ^ srchBIdx m) ^ 3 * 2 ^ bIn * 2 ^ 3 ≤ 8 * (m + 1) ^ 3 * 2 ^ bIn * 8 :=
    Nat.mul_le_mul_right 8 (Nat.mul_le_mul_right (2 ^ bIn) h3)
  linarith

/-- Upper bound `2 ^ (c * (Nat.log2 (n + 1) + 1)) ≤ (2 * (n + 1)) ^ c`. -/
theorem two_pow_mul_log2_le (c n : ℕ) :
    2 ^ (c * (Nat.log2 (n + 1) + 1)) ≤ (2 * (n + 1)) ^ c := by
  rw [mul_comm, pow_mul]
  exact Nat.pow_le_pow_left (two_pow_log2_succ_le n) c

/-- Coarse polynomial upper bound on `immWidth p s L` when `2^L ≤ 2 * (s + 2)`. -/
theorem immWidth_le_of_pow (p s L B : ℕ) (hL : 2 ^ L ≤ B) :
    immWidth p s L ≤ 2 * B * (s + 1) ^ 3 * (p + 1) ^ 2 + 1 := by
  dsimp only [immWidth_eq]
  have := Nat.mul_le_mul_right ((s + 1) ^ 3 * (p + 1) ^ 2) (Nat.mul_le_mul_left 2 hL)
  rw [mul_assoc (2 * 2 ^ L), mul_assoc (2 * B)]
  omega

/-- Coarse upper bound on `berkDetWidth p s D`. -/
theorem berkDetWidth_le (p s D : ℕ) :
    berkDetWidth p s D ≤
      (s * s + 1) * (4 * (s + 2) * ((s + 1) * (D + 1) + 1) ^ 3 * (p + 1) ^ 2 + 1) +
        s * (D + 1) * p := by
  have hlog : 2 ^ berkLog s ≤ 2 * (s + 2) := by
    dsimp only [berkLog_eq]
    rw [pow_succ']
    exact Nat.mul_le_mul_left 2 (Nat.log2_self_le (by omega))
  have hN1_le : berkN1 s D ≤ berkN2 s D := by dsimp only [berkN1_eq, berkN2_eq]; nlinarith
  have hw1 : berkW1 p s D ≤ berkW2 p s D := by
    dsimp only [berkW1_eq, berkW2_eq, immWidth_eq]
    have := Nat.pow_le_pow_left (Nat.add_le_add_right hN1_le 1) 3
    have := Nat.mul_le_mul_right ((p + 1) ^ 2)
      (Nat.mul_le_mul_left (2 * 2 ^ berkLog s) this)
    omega
  have hw2 : berkW2 p s D ≤ 4 * (s + 2) * ((s + 1) * (D + 1) + 1) ^ 3 * (p + 1) ^ 2 + 1 := by
    have := immWidth_le_of_pow p (berkN2 s D) (berkLog s) (2 * (s + 2)) hlog
    dsimp only [berkW2_eq, berkN2_eq] at this ⊢
    nlinarith
  dsimp only [berkDetWidth_eq, berkWdiag_eq]
  have hmul : s * s * berkW1 p s D ≤
      s * s * (4 * (s + 2) * ((s + 1) * (D + 1) + 1) ^ 3 * (p + 1) ^ 2 + 1) :=
    Nat.mul_le_mul_left _ (hw1.trans hw2)
  have hadd : (s * s + 1) * (4 * (s + 2) * ((s + 1) * (D + 1) + 1) ^ 3 * (p + 1) ^ 2 + 1) =
      s * s * (4 * (s + 2) * ((s + 1) * (D + 1) + 1) ^ 3 * (p + 1) ^ 2 + 1) +
      (4 * (s + 2) * ((s + 1) * (D + 1) + 1) ^ 3 * (p + 1) ^ 2 + 1) := by ring
  omega

/-- Coarse upper bound on `binomSqrtWidth p D`. -/
theorem binomSqrtWidth_le (p D : ℕ) :
    binomSqrtWidth p D ≤
      (D + 1) + (D + 1) * (4 * (D + 1) * (D + 2) ^ 3 * (p + 1) ^ 2 + 1) := by
  have hlog : 2 ^ sqrtLog D ≤ 2 * (D + 1) := two_pow_log2_succ_le D
  have hw := immWidth_le_of_pow p (D + 1) (sqrtLog D) (2 * (D + 1)) hlog
  have h1 : 2 * (2 * (D + 1)) * (D + 1 + 1) ^ 3 * (p + 1) ^ 2 + 1 =
      4 * (D + 1) * (D + 2) ^ 3 * (p + 1) ^ 2 + 1 := by ring
  rw [h1] at hw
  have := Nat.mul_le_mul_left (D + 1) hw
  rw [binomSqrtWidth_eq, sqrtWimm_eq]
  omega

/-- Coarse upper bound on `kasWidth Ecap`. -/
theorem kasWidth_le (Ecap : ℕ) :
    kasWidth Ecap ≤ (2 * Ecap + 2) * (2 * (2 * Ecap + 1) * (2 * Ecap + 1) ^ 3 + 1) := by
  have hlog : 2 ^ kasL Ecap ≤ 2 * (2 * Ecap + 1) := two_pow_log2_succ_le (2 * Ecap)
  rw [kasWidth_eq, kasWimm_eq, boolImmWidth_eq, kasD_eq]
  have h1 : 2 ^ kasL Ecap * (2 * Ecap + 1) ^ 3 + 1 ≤
      2 * (2 * Ecap + 1) * (2 * Ecap + 1) ^ 3 + 1 :=
    Nat.add_le_add_right (Nat.mul_le_mul_right _ hlog) 1
  have h2 := Nat.mul_le_mul_left (2 * Ecap + 2) h1
  have hrew : (2 * Ecap + 2) * (2 ^ kasL Ecap * (2 * Ecap + 1) ^ 3 + 1) =
      (2 ^ kasL Ecap * (2 * Ecap + 1) ^ 3 + 1) +
        (2 * Ecap + 1) * (2 ^ kasL Ecap * (2 * Ecap + 1) ^ 3 + 1) := by ring
  omega

/-- Standard polynomial-depth helper: if `f n ≤ C * (n + 1)^d`, then
`Nat.log2 (f n + 2) + 1 ≤ (d + Nat.log2 (C + 2) + 4) * (Nat.log2 n + 1)`. -/
theorem log2_poly_le (C d n : ℕ) {v : ℕ} (hv : v ≤ C * (n + 1) ^ d) :
    Nat.log2 (v + 2) + 1 ≤ (d + Nat.log2 (C + 2) + 4) * (Nat.log2 n + 1) := by
  have h1 : C + 2 < 2 ^ (Nat.log2 (C + 2) + 1) := Nat.lt_log2_self
  have h2 : n + 1 ≤ 2 ^ (Nat.log2 n + 1) := Nat.succ_le_of_lt Nat.lt_log2_self
  have hv2 : v + 2 ≤ (C + 2) * (n + 1) ^ d := by
    have hpow : 1 ≤ (n + 1) ^ d := Nat.one_le_pow d (n + 1) (Nat.succ_pos n)
    nlinarith
  have hlt : v + 2 < 2 ^ (Nat.log2 (C + 2) + 1 + d * (Nat.log2 n + 1)) := by
    rw [pow_add, mul_comm d, pow_mul]
    exact lt_of_le_of_lt hv2 (lt_of_lt_of_le
      (Nat.mul_lt_mul_of_pos_right h1 (by positivity))
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 d)))
  have hlog : Nat.log2 (v + 2) < Nat.log2 (C + 2) + 1 + d * (Nat.log2 n + 1) :=
    (Nat.log2_lt (by omega)).mpr hlt
  nlinarith

end LitExpandAndPoly

end Papers.arxiv_2512_09374
