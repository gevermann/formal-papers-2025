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

public import Papers.arxiv_2508_19392.UniformComp
public import CslibFrontier.Logics.FirstOrder.Ordered.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform `FO(≤, BIT)`-to-`LinearFAC0` Compiler

Compiles any `FO(≤, BIT)` bounded formula over the empty vocabulary on universe
`Fin (2 ^ (2 * ℓ(n) + 9))` into a constant-depth polynomial-size unbounded fan-in Boolean circuit
program whose direct connection predicates (`circGateKind`, `circGateArity`, `circGateWire`) are
computable in linear time on multi-tape Turing machines.
-/

public section

namespace Papers.arxiv_2508_19392

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean Turing Turing.MultiTapeTM
open FirstOrder FirstOrder.Language

/-! ### Part 2: Uniform `FO(≤, BIT)` Compiler on `Fin (2 ^ (2 * ell n + 9))` -/

/-- Bit-width `2 * ℓ(n) + 9` of each first-order variable slot at input size `n`. -/
@[expose] def foWidth (n : ℕ) : ℕ := 2 * ell n + 9
theorem foWidth_eq (n : ℕ) : foWidth n = 2 * ell n + 9 := rfl
/-- First-order structure universe size `2 ^ (2 * ℓ(n) + 9)` at input size `n`. -/
@[expose] def foDom (n : ℕ) : ℕ := 2 ^ foWidth n
theorem foDom_eq (n : ℕ) : foDom n = 2 ^ foWidth n := rfl
/-- Total number of `A`-variable assignments `(foDom n) ^ A` at input size `n`. -/
@[expose] def foStride (A n : ℕ) : ℕ := 2 ^ ((2 * A) * ell n + 9 * A)
theorem foStride_eq (A n : ℕ) : foStride A n = 2 ^ ((2 * A) * ell n + 9 * A) := rfl

/-- The first-order domain size `foDom n` is strictly positive. -/
theorem foDom_pos (n : ℕ) : 0 < foDom n := Nat.two_pow_pos _

/-- The first-order domain size `foDom n` is at least `512`. -/
theorem foDom_ge_512 (n : ℕ) : 512 ≤ foDom n := by
  have : 2 ^ 9 ≤ 2 ^ (2 * ell n + 9) := Nat.pow_le_pow_right (by decide) (by omega)
  simpa [foDom, foWidth] using this

/-- `foStride A n` equals `(foDom n) ^ A`. -/
theorem foStride_eq_pow (A n : ℕ) : foStride A n = (foDom n) ^ A := by
  dsimp only [foStride, foDom, foWidth]
  rw [← pow_mul]; congr 1; ring

private lemma foStride_pos (A n : ℕ) : 0 < foStride A n := Nat.two_pow_pos _

/-- Extracts the `t`-th base-`foDom n` digit of packed assignment index `idx`. -/
@[expose] def getSlot (t idx n : ℕ) : ℕ := (idx / foStride t n) % foDom n
theorem getSlot_eq (t idx n : ℕ) : getSlot t idx n = (idx / foStride t n) % foDom n := rfl

private def setSlot (t a idx n : ℕ) : ℕ := idx - getSlot t idx n * foStride t n + a * foStride t n

/-- Every extracted slot is strictly less than `foDom n`. -/
theorem getSlot_lt (t idx n : ℕ) : getSlot t idx n < foDom n :=
  Nat.mod_lt _ (foDom_pos n)

private lemma foStride_succ (t n : ℕ) : foStride (t + 1) n = foStride t n * foDom n := by
  rw [foStride_eq_pow, foStride_eq_pow, pow_succ]

private lemma setSlot_eq_decomp (t a idx n : ℕ) :
    setSlot t a idx n =
      (idx / foStride (t + 1) n) * foStride (t + 1) n + a * foStride t n + idx % foStride t n := by
  have h1 : idx = (idx / foStride t n) * foStride t n + idx % foStride t n := by
    have := Nat.div_add_mod idx (foStride t n); rw [mul_comm] at this; omega
  have h2 : idx / foStride t n =
      (idx / foStride (t + 1) n) * foDom n + getSlot t idx n := by
    rw [foStride_succ, ← Nat.div_div_eq_div_mul]
    have := Nat.div_add_mod (idx / foStride t n) (foDom n)
    rw [mul_comm] at this; dsimp only [getSlot]; omega
  have h3 : idx = (idx / foStride (t + 1) n) * foStride (t + 1) n +
      getSlot t idx n * foStride t n + idx % foStride t n := by
    calc idx = (idx / foStride t n) * foStride t n + idx % foStride t n := h1
      _ = ((idx / foStride (t + 1) n) * foDom n + getSlot t idx n) * foStride t n +
            idx % foStride t n := by rw [h2]
      _ = (idx / foStride (t + 1) n) * (foStride t n * foDom n) +
            getSlot t idx n * foStride t n + idx % foStride t n := by ring
      _ = (idx / foStride (t + 1) n) * foStride (t + 1) n +
            getSlot t idx n * foStride t n + idx % foStride t n := by rw [← foStride_succ]
  dsimp only [setSlot]
  omega

private lemma setSlot_lt {A t a idx n : ℕ} (ht : t < A) (ha : a < foDom n)
    (hidx : idx < foStride A n) : setSlot t a idx n < foStride A n := by
  rw [setSlot_eq_decomp]
  have hPB : foStride (t + 1) n * foStride (A - (t + 1)) n = foStride A n := by
    rw [foStride_eq_pow, foStride_eq_pow, foStride_eq_pow, ← pow_add, show t + 1 + (A - (t + 1)) =
      A by omega]
  have hq : idx / foStride (t + 1) n < foStride (A - (t + 1)) n :=
    (Nat.div_lt_iff_lt_mul (foStride_pos (t + 1) n)).mpr (by rw [mul_comm, hPB]; exact hidx)
  have hr : idx % foStride t n < foStride t n := Nat.mod_lt _ (foStride_pos t n)
  have hmid : a * foStride t n + idx % foStride t n < foStride (t + 1) n := by
    rw [foStride_succ, mul_comm (foStride t n)]
    have hmul : (a + 1) * foStride t n ≤ foDom n * foStride t n := Nat.mul_le_mul_right _ ha
    rw [Nat.succ_mul] at hmul; omega
  have htop : (idx / foStride (t + 1) n + 1) * foStride (t + 1) n ≤ foStride A n := by
    rw [← hPB, mul_comm (foStride (t + 1) n)]
    exact Nat.mul_le_mul_right _ hq
  rw [Nat.succ_mul] at htop; omega

private lemma getSlot_setSlot_eq {t a idx n : ℕ} (ha : a < foDom n) :
    getSlot t (setSlot t a idx n) n = a := by
  rw [setSlot_eq_decomp]
  dsimp only [getSlot]
  have hP := foStride_pos t n
  have hr : idx % foStride t n < foStride t n := Nat.mod_lt _ hP
  have hrew : (idx / foStride (t + 1) n) * foStride (t + 1) n + a * foStride t n +
      idx % foStride t n =
      foStride t n * ((idx / foStride (t + 1) n) * foDom n + a) + idx % foStride t n := by
    rw [foStride_succ]; ring
  rw [hrew, Nat.mul_add_div hP, Nat.div_eq_of_lt hr, add_zero,
    Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt ha]

private lemma getSlot_setSlot_ne {s t a idx n : ℕ} (hne : s ≠ t) (ha : a < foDom n) :
    getSlot s (setSlot t a idx n) n = getSlot s idx n := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hdiv : foStride (s + 1) n ∣ foStride t n := by
      rw [foStride_eq_pow, foStride_eq_pow]
      exact pow_dvd_pow _ (by omega)
    rcases hdiv with ⟨c, hc⟩
    have hmod_eq : setSlot t a idx n % foStride (s + 1) n = idx % foStride (s + 1) n := by
      have h1 : idx = (idx / foStride (t + 1) n) * foStride (t + 1) n +
          getSlot t idx n * foStride t n + idx % foStride t n := by
        have h' := setSlot_eq_decomp t (getSlot t idx n) idx n
        dsimp only [setSlot] at h'
        have hle : getSlot t idx n * foStride t n ≤ idx :=
          (Nat.mul_le_mul_right _ (Nat.mod_le _ _)).trans (Nat.div_mul_le_self _ _)
        omega
      have hd1 : foStride (s + 1) n ∣ foStride (t + 1) n := by
        rw [foStride_succ t, hc, mul_assoc]; exact dvd_mul_right _ _
      rcases hd1 with ⟨c1, hc1⟩
      have hmod : ∀ q1 q2 r : ℕ,
          (q1 * (foStride (s + 1) n * c1) + q2 * (foStride (s + 1) n * c) + r) %
            foStride (s + 1) n = r % foStride (s + 1) n := fun q1 q2 r => by
        rw [show q1 * (foStride (s + 1) n * c1) + q2 * (foStride (s + 1) n * c) + r =
            foStride (s + 1) n * (q1 * c1 + q2 * c) + r by ring, Nat.mul_add_mod]
      rw [setSlot_eq_decomp, hc1, hc, hmod]
      conv_rhs => rw [h1, hc1, hc, hmod]
    dsimp only [getSlot]
    have hstep : ∀ z, (z / foStride s n) % foDom n = (z % foStride (s + 1) n) / foStride s n := by
      intro z
      rw [foStride_succ, Nat.mod_mul_right_div_self]
    rw [hstep, hstep, hmod_eq]
  · have hdiv : foStride (t + 1) n ∣ foStride s n := by
      rw [foStride_eq_pow, foStride_eq_pow]
      exact pow_dvd_pow _ (by omega)
    rcases hdiv with ⟨c, hc⟩
    have hq_eq : setSlot t a idx n / foStride (t + 1) n = idx / foStride (t + 1) n := by
      rw [setSlot_eq_decomp]
      have hr : idx % foStride t n < foStride t n := Nat.mod_lt _ (foStride_pos t n)
      have hmid : a * foStride t n + idx % foStride t n < foStride (t + 1) n := by
        rw [foStride_succ, mul_comm (foStride t n)]
        have hmul : (a + 1) * foStride t n ≤ foDom n * foStride t n := Nat.mul_le_mul_right _ ha
        rw [Nat.succ_mul] at hmul; omega
      rw [add_assoc, mul_comm (idx / foStride (t + 1) n),
        Nat.mul_add_div (foStride_pos (t + 1) n), Nat.div_eq_of_lt hmid, add_zero]
    dsimp only [getSlot]
    rw [hc, ← Nat.div_div_eq_div_mul, hq_eq, Nat.div_div_eq_div_mul]

private theorem cid_getSlot {α : Type} {encIn : α ↪ List Bool} (t : ℕ)
    {fIdx fN : α → ℕ}
    (hIdx : ComputableInDegree fIdx encIn encNat 1 1)
    (hN : ComputableInDegree fN encIn encNat 1 1) :
    ComputableInDegree (fun x => getSlot t (fIdx x) (fN x)) encIn encNat 1 1 :=
  ((cid_modByPowTwoMulEll 2 9).comp
    (((cid_divByPowTwoMulEll (2 * t) (9 * t)).comp (hIdx.prod hN)).prod hN)).mono

private theorem cid_setSlot {α : Type} {encIn : α ↪ List Bool} (t : ℕ)
    {fA fIdx fN : α → ℕ}
    (hA : ComputableInDegree fA encIn encNat 1 1)
    (hIdx : ComputableInDegree fIdx encIn encNat 1 1)
    (hN : ComputableInDegree fN encIn encNat 1 1) :
    ComputableInDegree (fun x => setSlot t (fA x) (fIdx x) (fN x)) encIn encNat 1 1 := by
  have hslot := cid_getSlot t hIdx hN
  have hsub : ComputableInDegree
      (fun x => fIdx x - getSlot t (fIdx x) (fN x) * 2 ^ ((2 * t) * ell (fN x) + 9 * t))
      encIn encNat 1 1 :=
    (cid_natSub.comp
      (hIdx.prod ((cid_shiftLeftByEll (2 * t) (9 * t)).comp (hslot.prod hN)))).mono
  have hadd : ComputableInDegree (fun x => setSlot t (fA x) (fIdx x) (fN x)) encIn encNat 1 1 :=
    (ComputableInDegree.natAdd.comp
      (hsub.prod ((cid_shiftLeftByEll (2 * t) (9 * t)).comp (hA.prod hN)))).mono
  exact hadd

/-- Ordered arithmetic first-order language `FO(≤, BIT)` over the empty vocabulary. -/
abbrev emptyOrdLang : Language := Cslib.Logic.FO.Ordered.language Language.empty

/-- Canonical empty-language structure on `Fin N`. -/
@[expose, instance_reducible] def emptyFinStruct (N : ℕ) : Language.empty.Structure (Fin N) where
  funMap f := f.elim
  RelMap r := r.elim

private def foTermVal {r k : ℕ} : emptyOrdLang.Term (Fin r ⊕ Fin k) → ℕ → ℕ → ℕ
  | .var (.inl i), idx, n => getSlot i.val idx n
  | .var (.inr j), idx, n => getSlot (r + j.val) idx n
  | .func (.inl f) _, _, _ => f.elim
  | .func (.inr c) _, _, n => c.index (foDom n)

private lemma foTermVal_lt {r k : ℕ} (t : emptyOrdLang.Term (Fin r ⊕ Fin k)) (idx n : ℕ) :
    foTermVal t idx n < foDom n := by
  rcases t with (i | j) | ⟨f | c, _⟩
  · exact getSlot_lt i.val idx n
  · exact getSlot_lt (r + j.val) idx n
  · exact f.elim
  · exact c.index_lt (by have := foDom_ge_512 n; omega)

/-- Decodes the `r` free-variable slots from assignment index `idx`. -/
@[expose] def decodeFree (r idx n : ℕ) : Fin r → Fin (foDom n) :=
  fun i => ⟨getSlot i.val idx n, getSlot_lt i.val idx n⟩
theorem decodeFree_eq (r idx n : ℕ) (i : Fin r) :
    decodeFree r idx n i = ⟨getSlot i.val idx n, getSlot_lt i.val idx n⟩ := rfl

/-- Decodes the `k` bound-variable slots from assignment index `idx`. -/
@[expose] def decodeBound (r k idx n : ℕ) : Fin k → Fin (foDom n) :=
  fun j => ⟨getSlot (r + j.val) idx n, getSlot_lt (r + j.val) idx n⟩

private lemma foTermVal_eq_realize {r k : ℕ} (t : emptyOrdLang.Term (Fin r ⊕ Fin k)) (idx n : ℕ) :
    let _ : Language.empty.Structure (Fin (foDom n)) := emptyFinStruct (foDom n)
    let _ : Fact (2 ≤ foDom n) := ⟨by have := foDom_ge_512 n; omega⟩
    foTermVal t idx n =
      (t.realize (Sum.elim (decodeFree r idx n) (decodeBound r k idx n))).val := by
  let _ : Language.empty.Structure (Fin (foDom n)) := emptyFinStruct (foDom n)
  let _ : Fact (2 ≤ foDom n) := ⟨by have := foDom_ge_512 n; omega⟩
  rcases t with (i | j) | ⟨f | c, _⟩
  · rfl
  · rfl
  · exact f.elim
  · cases c <;> rfl

private theorem cid_foTermVal {α : Type} {encIn : α ↪ List Bool} {r k : ℕ}
    (t : emptyOrdLang.Term (Fin r ⊕ Fin k))
    {fIdx fN : α → ℕ}
    (hIdx : ComputableInDegree fIdx encIn encNat 1 1)
    (hN : ComputableInDegree fN encIn encNat 1 1) :
    ComputableInDegree (fun x => foTermVal t (fIdx x) (fN x)) encIn encNat 1 1 := by
  rcases t with (i | j) | ⟨f | c, _⟩
  · exact cid_getSlot i.val hIdx hN
  · exact cid_getSlot (r + j.val) hIdx hN
  · exact f.elim
  · cases c with
    | zero => exact (ComputableInDegree.const (encIn := encIn) (encMid := encNat) 0).mono
    | one => exact (ComputableInDegree.const (encIn := encIn) (encMid := encNat) 1).mono
    | max =>
      have hmax : ComputableInDegree (fun x => 2 ^ (2 * ell (fN x) + 9) - 1) encIn encNat 1 1 :=
        (cid_natSub.comp (((cid_powTwoMulEll 2 9).comp hN).prod
          (ComputableInDegree.const (encIn := encIn) (encMid := encNat) 1))).mono
      exact hmax.of_enc_eq fun x => by
        congr 1

/-- Quantifier nesting depth of an `emptyOrdLang` bounded formula. -/
noncomputable def foQuantDepth {r : ℕ} :
    ∀ {k : ℕ}, emptyOrdLang.BoundedFormula (Fin r) k → ℕ
  | _, .falsum => 0
  | _, .equal _ _ => 0
  | _, .rel _ _ => 0
  | _, .imp φ₁ φ₂ => max (foQuantDepth φ₁) (foQuantDepth φ₂)
  | _, .all φ₁ => foQuantDepth φ₁ + 1

/-- Number of `foStride`-sized gate blocks emitted when compiling an `FO(≤, BIT)` formula. -/
noncomputable def foBlocks {r : ℕ} :
    ∀ {k : ℕ}, emptyOrdLang.BoundedFormula (Fin r) k → ℕ
  | _, .falsum => 1
  | _, .equal _ _ => 1
  | _, .rel _ _ => 1
  | _, .imp φ₁ φ₂ => foBlocks φ₁ + foBlocks φ₂ + 2
  | _, .all φ₁ => foBlocks φ₁ + 1

/-- Every compiled `FO(≤, BIT)` formula uses at least one gate block. -/
theorem foBlocks_pos {r k : ℕ} (φ : emptyOrdLang.BoundedFormula (Fin r) k) :
    0 < foBlocks φ := by
  induction φ <;> simp [foBlocks]

/-- Constant circuit-depth upper bound for a compiled `FO(≤, BIT)` formula. -/
noncomputable def foDepthBound {r : ℕ} :
    ∀ {k : ℕ}, emptyOrdLang.BoundedFormula (Fin r) k → ℕ
  | _, .falsum => 1
  | _, .equal _ _ => 1
  | _, .rel _ _ => 1
  | _, .imp φ₁ φ₂ => max (foDepthBound φ₁) (foDepthBound φ₂) + 2
  | _, .all φ₁ => foDepthBound φ₁ + 1

/-- Shift gate indices of a wire by `off`, leaving input wires unchanged. -/
private def shiftGateWire (off : ℕ) {n m k : ℕ} (h : off + m ≤ k) : Wire n m → Wire n k
  | .input i => .input i
  | .gate j => .gate ⟨off + j.val, by have := j.isLt; omega⟩

/-- Gate-line specification compiling an `FO(≤, BIT)` formula to a uniform circuit program. -/
noncomputable def linesFO (A : ℕ) {r : ℕ} :
    ∀ {k : ℕ} (φ : emptyOrdLang.BoundedFormula (Fin r) k),
      r + k + foQuantDepth φ ≤ A →
      ∀ (n : ℕ) (g : Fin (foBlocks φ * foStride A n)), Line Unbounded.signature (0 * n) g.val
  | _, .falsum, _, _, _ => ⟨.or 0, Fin.elim0⟩
  | _, .equal t₁ t₂, _, n, g =>
    if foTermVal t₁ g.val n = foTermVal t₂ g.val n then ⟨.and 0, Fin.elim0⟩ else ⟨.or 0, Fin.elim0⟩
  | _, .rel (.inl R) _, _, _, _ => R.elim
  | _, .rel (.inr .le) ts, _, n, g =>
    if foTermVal (ts 0) g.val n ≤ foTermVal (ts 1) g.val n then
      ⟨.and 0, Fin.elim0⟩ else ⟨.or 0, Fin.elim0⟩
  | _, .rel (.inr .bit) ts, _, n, g =>
    if (foTermVal (ts 0) g.val n).testBit (foTermVal (ts 1) g.val n) then
      ⟨.and 0, Fin.elim0⟩ else ⟨.or 0, Fin.elim0⟩
  | _, .imp φ₁ φ₂, hA, n, g =>
    let W := foStride A n
    let B₁ := foBlocks φ₁
    let B₂ := foBlocks φ₂
    let hA₁ : r + _ + foQuantDepth φ₁ ≤ A := by simp only [foQuantDepth] at hA; omega
    let hA₂ : r + _ + foQuantDepth φ₂ ≤ A := by simp only [foQuantDepth] at hA; omega
    if h1 : g.val < B₁ * W then
      linesFO A φ₁ hA₁ n ⟨g.val, h1⟩
    else if h2 : g.val < (B₁ + B₂) * W then
      let hlt_sub : g.val - B₁ * W < B₂ * W := by rw [add_mul] at h2; omega
      (linesFO A φ₂ hA₂ n ⟨g.val - B₁ * W, hlt_sub⟩).mapWires
        (shiftGateWire (B₁ * W) (by dsimp only; omega))
    else if h3 : g.val < (B₁ + B₂ + 1) * W then
      let idx := g.val - (B₁ + B₂) * W
      ⟨.not, fun _ => .gate ⟨(B₁ - 1) * W + idx, by
        have hp := foBlocks_pos φ₁
        have hW : (B₁ - 1 + 1) * W = B₁ * W := by rw [Nat.sub_add_cancel hp]
        rw [Nat.succ_mul] at hW
        have hlt : idx < W := by rw [add_mul, one_mul] at h3; omega
        omega⟩⟩
    else
      let idx := g.val - (B₁ + B₂ + 1) * W
      ⟨.or 2, fun a =>
        if a.val = 0 then
          .gate ⟨(B₁ + B₂) * W + idx, by
            have hlt : idx < W := by
              have hg : g.val < (B₁ + B₂ + 2) * W := g.isLt
              have hW : (B₁ + B₂ + 2) * W = (B₁ + B₂ + 1) * W + W := by ring
              omega
            have hW1 : (B₁ + B₂ + 1) * W = (B₁ + B₂) * W + W := by ring
            omega⟩
        else
          .gate ⟨(B₁ + B₂ - 1) * W + idx, by
            have hp₂ := foBlocks_pos φ₂
            have hlt : idx < W := by
              have hg : g.val < (B₁ + B₂ + 2) * W := g.isLt
              have hW : (B₁ + B₂ + 2) * W = (B₁ + B₂ + 1) * W + W := by ring
              omega
            have hW : (B₁ + B₂ - 1 + 1) * W = (B₁ + B₂) * W := by rw [Nat.sub_add_cancel (by omega)]
            rw [Nat.succ_mul] at hW; omega⟩⟩
  | k, .all φ₁, hA, n, g =>
    let W := foStride A n
    let B₁ := foBlocks φ₁
    let hA₁ : r + (k + 1) + foQuantDepth φ₁ ≤ A := by simp only [foQuantDepth] at hA; omega
    if h1 : g.val < B₁ * W then
      linesFO A φ₁ hA₁ n ⟨g.val, h1⟩
    else
      let idx := g.val - B₁ * W
      ⟨.and (foDom n), fun a =>
        .gate ⟨(B₁ - 1) * W + setSlot (r + k) a.val idx n, by
          have hp := foBlocks_pos φ₁
          have hlt : idx < W := by
            have hg : g.val < (B₁ + 1) * W := g.isLt
            have hW : (B₁ + 1) * W = B₁ * W + W := by ring
            omega
          have hset : setSlot (r + k) a.val idx n < W :=
            setSlot_lt (by omega) a.isLt hlt
          have hW : (B₁ - 1 + 1) * W = B₁ * W := by rw [Nat.sub_add_cancel hp]
          rw [Nat.succ_mul] at hW; omega⟩⟩

private lemma foLineDepth_congr {n m S : ℕ} (wd : Wire n S → ℕ) (hle : m ≤ S)
    {l₁ l₂ : Line Unbounded.signature n m} (h : l₁ = l₂) :
    (l₁.mapWires (wireCastLE hle)).depth wd = (l₂.mapWires (wireCastLE hle)).depth wd := by
  subst h; rfl

private lemma foLineEval_congr {n m S : ℕ} (inp : Fin n → Bool) (ev : Fin S → Bool) (hle : m ≤ S)
    {l₁ l₂ : Line Unbounded.signature n m} (h : l₁ = l₂) :
    (l₁.mapWires (wireCastLE hle)).eval Unbounded.interpretation inp ev =
      (l₂.mapWires (wireCastLE hle)).eval Unbounded.interpretation inp ev := by
  subst h; rfl

/-- Inductive `∀'` step for `fo_depth_and_trace`. -/
private theorem fo_depth_and_trace_all (A : ℕ) {r k : ℕ}
    (φ₁ : emptyOrdLang.BoundedFormula (Fin r) (k + 1))
    (hA : r + k + foQuantDepth φ₁.all ≤ A) (n : ℕ)
    (ih₁ :
      let _ : Language.empty.Structure (Fin (foDom n)) := emptyFinStruct (foDom n)
      let _ : Fact (2 ≤ foDom n) := ⟨by have := foDom_ge_512 n; omega⟩
      have hA₁ : r + (k + 1) + foQuantDepth φ₁ ≤ A := by simp only [foQuantDepth] at hA; omega
      let prog := mkProgram (foBlocks φ₁ * foStride A n) (linesFO A φ₁ hA₁ n)
      let zeroInp : Fin (0 * n) → Bool := fun i => Fin.elim0 (Fin.cast (Nat.zero_mul n) i)
      (∀ g : Fin (foBlocks φ₁ * foStride A n), prog.depths g ≤ foDepthBound φ₁) ∧
      (∀ g : Fin (foBlocks φ₁ * foStride A n), (prog.lines g).op.arity ≤ foDom n) ∧
      (∀ (idx : ℕ) (hidx : idx < foStride A n),
        prog.trace Unbounded.interpretation zeroInp
          (.gate ⟨(foBlocks φ₁ - 1) * foStride A n + idx, by
            have hp := foBlocks_pos φ₁
            have hW : (foBlocks φ₁ - 1 + 1) * foStride A n = foBlocks φ₁ * foStride A n := by
              rw [Nat.sub_add_cancel hp]
            rw [Nat.succ_mul] at hW; omega⟩) = true ↔
          φ₁.Realize (decodeFree r idx n) (decodeBound r (k + 1) idx n))) :
    let _ : Language.empty.Structure (Fin (foDom n)) := emptyFinStruct (foDom n)
    let _ : Fact (2 ≤ foDom n) := ⟨by have := foDom_ge_512 n; omega⟩
    let prog := mkProgram (foBlocks φ₁.all * foStride A n) (linesFO A φ₁.all hA n)
    let zeroInp : Fin (0 * n) → Bool := fun i => Fin.elim0 (Fin.cast (Nat.zero_mul n) i)
    (∀ g : Fin (foBlocks φ₁.all * foStride A n), prog.depths g ≤ foDepthBound φ₁.all) ∧
    (∀ g : Fin (foBlocks φ₁.all * foStride A n), (prog.lines g).op.arity ≤ foDom n) ∧
    (∀ (idx : ℕ) (hidx : idx < foStride A n),
      prog.trace Unbounded.interpretation zeroInp
        (.gate ⟨(foBlocks φ₁.all - 1) * foStride A n + idx, by
          have hp := foBlocks_pos φ₁.all
          have hW : (foBlocks φ₁.all - 1 + 1) * foStride A n = foBlocks φ₁.all * foStride A n := by
            rw [Nat.sub_add_cancel hp]
          rw [Nat.succ_mul] at hW; omega⟩) = true ↔
        φ₁.all.Realize (decodeFree r idx n) (decodeBound r k idx n)) := by
  let _ : Language.empty.Structure (Fin (foDom n)) := emptyFinStruct (foDom n)
  let _ : Fact (2 ≤ foDom n) := ⟨by have := foDom_ge_512 n; omega⟩
  let zeroInp : Fin (0 * n) → Bool := fun i => Fin.elim0 (Fin.cast (Nat.zero_mul n) i)
  have hA₁ : r + (k + 1) + foQuantDepth φ₁ ≤ A := by simp only [foQuantDepth] at hA; omega
  obtain ⟨hD₁, hAr₁, hTr₁⟩ := ih₁
  set W := foStride A n
  set B₁ := foBlocks φ₁
  set S := foBlocks φ₁.all * W
  have hSeq : S = (B₁ + 1) * W := rfl
  have hSeq' : S = B₁ * W + W := by dsimp [S, B₁, foBlocks]; ring
  have hS_def : foBlocks φ₁.all * foStride A n = B₁ * W + W := hSeq'
  have hB₁W : B₁ * W = foBlocks φ₁ * foStride A n := rfl
  have hSub₁ : (∀ j : Fin (B₁ * W),
      (mkProgram S (linesFO A φ₁.all hA n)).trace Unbounded.interpretation zeroInp
        (.gate ⟨0 + j.val, by have := j.isLt; omega⟩) =
      (mkProgram (B₁ * W) (linesFO A φ₁ hA₁ n)).trace Unbounded.interpretation zeroInp
        (.gate j)) ∧
      (∀ j : Fin (B₁ * W),
        (mkProgram S (linesFO A φ₁.all hA n)).depths ⟨0 + j.val, by have := j.isLt; omega⟩ ≤
        0 + (mkProgram (B₁ * W) (linesFO A φ₁ hA₁ n)).depths j) := by
    have hLine1 : ∀ (j : Fin (B₁ * W)),
        linesFO A φ₁.all hA n ⟨0 + j.val, by have := j.isLt; omega⟩ =
          linesFO A φ₁ hA₁ n ⟨0 + j.val, by have := j.isLt; omega⟩ := fun j => by
      dsimp only [linesFO]; exact dite_eq_left (by have := j.isLt; omega)
    have hop : ∀ j : Fin (B₁ * W),
        (linesFO A φ₁.all hA n ⟨0 + j.val, by have := j.isLt; omega⟩).op =
          ((mkProgram (B₁ * W) (linesFO A φ₁ hA₁ n)).lines j).op := fun j => by
      rw [hLine1 j, lines_mkProgram, Line.mapWires_op]
      have hstep : ∀ (kv : ℕ) (h : kv < B₁ * W), kv = j.val →
          (linesFO A φ₁ hA₁ n ⟨kv, h⟩).op = (linesFO A φ₁ hA₁ n j).op := by
        intro kv h hkv; rcases j with ⟨jv, hjv⟩; dsimp only at hkv; subst hkv; rfl
      exact hstep (0 + j.val) (by have := j.isLt; omega) (Nat.zero_add j.val)
    have hIn : ∀ (j : Fin (B₁ * W))
        (a : Fin ((linesFO A φ₁.all hA n ⟨0 + j.val, by have := j.isLt; omega⟩).op.arity))
        (i : Fin (0 * n)),
        ((mkProgram (B₁ * W) (linesFO A φ₁ hA₁ n)).lines j).wires
          (Fin.cast (congrArg Unbounded.Op.arity (hop j)) a) = .input i →
        (linesFO A φ₁.all hA n ⟨0 + j.val, by have := j.isLt; omega⟩).wires a =
          wireCastLE (Nat.le_add_right 0 j.val) (.input i : Wire (0 * n) 0) :=
      fun _ _ i _ => Fin.elim0 (Fin.cast (by omega) i)
    have hGt : ∀ (j : Fin (B₁ * W))
        (a : Fin ((linesFO A φ₁.all hA n ⟨0 + j.val, by have := j.isLt; omega⟩).op.arity))
        (m : Fin (B₁ * W)),
        ((mkProgram (B₁ * W) (linesFO A φ₁ hA₁ n)).lines j).wires
          (Fin.cast (congrArg Unbounded.Op.arity (hop j)) a) = .gate m →
        ∃ hlt : 0 + m.val < 0 + j.val,
          (linesFO A φ₁.all hA n ⟨0 + j.val, by have := j.isLt; omega⟩).wires a =
            .gate ⟨0 + m.val, hlt⟩ := fun j a m hw => by
      have hstep : ∀ (kv : ℕ) (h1 : kv < S) (h2 : kv < B₁ * W) (hkv : kv = j.val)
          (hEq : linesFO A φ₁.all hA n ⟨kv, h1⟩ = linesFO A φ₁ hA₁ n ⟨kv, h2⟩)
          (hop' : (linesFO A φ₁.all hA n ⟨kv, h1⟩).op =
            ((mkProgram (B₁ * W) (linesFO A φ₁ hA₁ n)).lines j).op)
          (a' : Fin (linesFO A φ₁.all hA n ⟨kv, h1⟩).op.arity),
          ((mkProgram (B₁ * W) (linesFO A φ₁ hA₁ n)).lines j).wires
            (Fin.cast (congrArg Unbounded.Op.arity hop') a') = .gate m →
          ∃ hlt : 0 + m.val < kv,
            (linesFO A φ₁.all hA n ⟨kv, h1⟩).wires a' = .gate ⟨0 + m.val, hlt⟩ := by
        intro kv h1 h2 hkv hEq hop' a' hw'
        rcases j with ⟨jv, hjv⟩; dsimp only at hkv; subst hkv
        rw [line_wires_of_eq hEq a']
        have hl := lines_mkProgram (B₁ * W) (linesFO A φ₁ hA₁ n) ⟨kv, hjv⟩
        have hwc : ((mkProgram (B₁ * W) (linesFO A φ₁ hA₁ n)).lines ⟨kv, hjv⟩).wires
            (Fin.cast (congrArg Unbounded.Op.arity hop') a') =
            wireCastLE (Nat.le_of_lt hjv)
              ((linesFO A φ₁ hA₁ n ⟨kv, h2⟩).wires
                (Fin.cast (congrArg Unbounded.Op.arity (congrArg Line.op hEq)) a')) := by
          rw [line_wires_of_eq hl]; rfl
        rw [hwc] at hw'
        cases hw0 : (linesFO A φ₁ hA₁ n ⟨kv, h2⟩).wires
            (Fin.cast (congrArg Unbounded.Op.arity (congrArg Line.op hEq)) a') with
        | input i => exact Fin.elim0 (Fin.cast (by omega) i)
        | gate g' =>
          simp only [hw0, wireCastLE_gate] at hw'; cases hw'
          exact ⟨by have := g'.isLt; dsimp only at this ⊢; omega, by simp⟩
      exact hstep (0 + j.val) (by have := j.isLt; omega) (by have := j.isLt; omega)
        (Nat.zero_add j.val) (hLine1 j) (hop j) a hw
    exact ⟨trace_mkProgram_subblock Unbounded.interpretation zeroInp _ _ 0
        (by omega) Wire.input zeroInp (fun _ => rfl) hop hIn hGt,
      depths_mkProgram_subblock_le _ _ 0 0 (by omega) Wire.input (fun _ => le_rfl) hop hIn hGt⟩
  have hDepAt : ∀ g : Fin S,
      (mkProgram S (linesFO A φ₁.all hA n)).depths g =
        ((mkProgram S (linesFO A φ₁.all hA n)).lines g).depth
          (mkProgram S (linesFO A φ₁.all hA n)).wireDepths :=
    program_depths_eq (mkProgram S (linesFO A φ₁.all hA n))
  refine ⟨fun g => ?_, fun g => ?_, fun idx hidx => ?_⟩
  · by_cases h1 : g.val < B₁ * W
    · have := (hSub₁.2 ⟨g.val, h1⟩).trans (by simpa using hD₁ ⟨g.val, h1⟩)
      dsimp only [foDepthBound]; simpa using this.trans (by omega)
    · rw [hDepAt, lines_mkProgram]
      have hL : linesFO A φ₁.all hA n g =
          ⟨.and (foDom n), fun a =>
            .gate ⟨(B₁ - 1) * W + setSlot (r + k) a.val (g.val - B₁ * W) n, by
              have hp := foBlocks_pos φ₁
              have hlt : g.val - B₁ * W < W := by have hg := g.isLt; omega
              have hset := setSlot_lt (by omega : r + k < A) a.isLt hlt
              have hW : (B₁ - 1 + 1) * W = B₁ * W := by rw [Nat.sub_add_cancel hp]
              rw [Nat.succ_mul] at hW; omega⟩⟩ := by
        dsimp only [linesFO]; exact dite_eq_right h1
      rw [foLineDepth_congr _ _ hL]
      dsimp only [Line.depth, Line.mapWires_op, Line.mapWires_wires, foDepthBound]
      refine Nat.add_le_add_right
        (foldl_max_le _ 0 (foDepthBound φ₁) (Nat.zero_le _) fun a => ?_) 1
      have hp := foBlocks_pos φ₁
      have hlt : g.val - B₁ * W < W := by have hg := g.isLt; omega
      have hset := setSlot_lt (by omega : r + k < A) a.isLt hlt
      have hW : (B₁ - 1 + 1) * W = B₁ * W := by rw [Nat.sub_add_cancel hp]
      rw [Nat.succ_mul] at hW
      have hltB : (B₁ - 1) * W + setSlot (r + k) a.val (g.val - B₁ * W) n < B₁ * W := by omega
      have hd := (hSub₁.2 ⟨(B₁ - 1) * W + setSlot (r + k) a.val (g.val - B₁ * W) n,
        hltB⟩).trans (by simpa using hD₁ ⟨_, hltB⟩)
      simpa [Program.wireDepths] using hd
  · rw [lines_mkProgram, Line.mapWires_op]; dsimp only [linesFO]
    by_cases h1 : g.val < B₁ * W
    · rw [dite_eq_left h1]
      have := hAr₁ ⟨g.val, h1⟩; rw [lines_mkProgram, Line.mapWires_op] at this; exact this
    · rw [dite_eq_right h1]
  · have hidx_top : (foBlocks φ₁.all - 1) * foStride A n + idx = B₁ * W + idx := by
      dsimp only [foBlocks, B₁, W]; rw [Nat.add_sub_cancel]
    simp only [hidx_top]
    change (mkProgram S (linesFO A φ₁.all hA n)).eval Unbounded.interpretation zeroInp
      ⟨B₁ * W + idx, _⟩ = true ↔ _
    rw [← Program.lines_eval, lines_mkProgram]
    have hL : linesFO A φ₁.all hA n ⟨B₁ * W + idx, by omega⟩ =
        ⟨.and (foDom n), fun a =>
          .gate ⟨(B₁ - 1) * W + setSlot (r + k) a.val idx n, by
            have hp := foBlocks_pos φ₁
            have hset := setSlot_lt (by omega : r + k < A) a.isLt hidx
            have hW : (B₁ - 1 + 1) * W = B₁ * W := by rw [Nat.sub_add_cancel hp]
            rw [Nat.succ_mul] at hW; dsimp only; omega⟩⟩ := by
      dsimp only [linesFO]
      rw [dite_eq_right (by omega)]
      dsimp only [B₁, W]; simp only [Nat.add_sub_cancel_left]
    rw [foLineEval_congr _ _ _ hL, Line.eval]
    dsimp only [Line.mapWires]
    rw [Unbounded.interpretation_and]
    simp only [BoundedFormula.Realize, decide_eq_true_eq, Function.comp_apply]
    refine forall_congr' fun a => ?_
    have hp := foBlocks_pos φ₁
    have hset := setSlot_lt (by omega : r + k < A) a.isLt hidx
    have hW : (B₁ - 1 + 1) * W = B₁ * W := by rw [Nat.sub_add_cancel hp]
    rw [Nat.succ_mul] at hW
    have ht1 := hSub₁.1 ⟨(B₁ - 1) * W + setSlot (r + k) a.val idx n, by omega⟩
    simp only [zero_add] at ht1
    have hWire : Wire.elim zeroInp
        ((mkProgram S (linesFO A φ₁.all hA n)).eval Unbounded.interpretation zeroInp)
        (wireCastLE (Nat.le_of_lt (show B₁ * W + idx < S by omega))
          (.gate ⟨(B₁ - 1) * W + setSlot (r + k) a.val idx n, by omega⟩)) =
        (mkProgram S (linesFO A φ₁.all hA n)).trace Unbounded.interpretation zeroInp
          (.gate ⟨(B₁ - 1) * W + setSlot (r + k) a.val idx n, by omega⟩) := rfl
    rw [hWire, ht1, hTr₁ _ hset]
    have hfree : decodeFree r (setSlot (r + k) a.val idx n) n = decodeFree r idx n := by
      funext i; ext; exact getSlot_setSlot_ne (by have := i.isLt; omega) a.isLt
    have hbound : decodeBound r (k + 1) (setSlot (r + k) a.val idx n) n =
        Fin.snoc (decodeBound r k idx n) a := by
      funext j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · rw [Fin.snoc_last]; ext; exact getSlot_setSlot_eq a.isLt
      · rw [Fin.snoc_castSucc]; ext
        dsimp only [decodeBound]
        exact getSlot_setSlot_ne (by have := i.isLt; simp only [Fin.val_castSucc]; omega) a.isLt
    rw [hfree, hbound]

/-- Depth, fan-in, and semantic realization correctness for the compiled `FO(≤, BIT)` circuit. -/
theorem fo_depth_and_trace (A : ℕ) {r k : ℕ}
    (φ : emptyOrdLang.BoundedFormula (Fin r) k) (hA : r + k + foQuantDepth φ ≤ A) (n : ℕ) :
    let _ : Language.empty.Structure (Fin (foDom n)) := emptyFinStruct (foDom n)
    let _ : Fact (2 ≤ foDom n) := ⟨by have := foDom_ge_512 n; omega⟩
    let prog := mkProgram (foBlocks φ * foStride A n) (linesFO A φ hA n)
    let zeroInp : Fin (0 * n) → Bool := fun i => Fin.elim0 (Fin.cast (Nat.zero_mul n) i)
    (∀ g : Fin (foBlocks φ * foStride A n), prog.depths g ≤ foDepthBound φ) ∧
    (∀ g : Fin (foBlocks φ * foStride A n), (prog.lines g).op.arity ≤ foDom n) ∧
    (∀ (idx : ℕ) (hidx : idx < foStride A n),
      prog.trace Unbounded.interpretation zeroInp
        (.gate ⟨(foBlocks φ - 1) * foStride A n + idx, by
          have hp := foBlocks_pos φ
          have hW : (foBlocks φ - 1 + 1) * foStride A n = foBlocks φ * foStride A n := by
            rw [Nat.sub_add_cancel hp]
          rw [Nat.succ_mul] at hW; omega⟩) = true ↔
        φ.Realize (decodeFree r idx n) (decodeBound r k idx n)) := by
  let _ : Language.empty.Structure (Fin (foDom n)) := emptyFinStruct (foDom n)
  let _ : Fact (2 ≤ foDom n) := ⟨by have := foDom_ge_512 n; omega⟩
  let zeroInp : Fin (0 * n) → Bool := fun i => Fin.elim0 (Fin.cast (Nat.zero_mul n) i)
  induction φ with
  | falsum =>
    refine ⟨fun g => depths_mkProgram_le _ _ (fun _ => 1)
        (fun _ => ⟨by omega, fun a => Fin.elim0 a⟩) g,
      fun g => by rw [lines_mkProgram, Line.mapWires_op]; exact Nat.zero_le _,
      fun idx hidx => ?_⟩
    change (mkProgram _ _).eval Unbounded.interpretation zeroInp _ = true ↔ _
    rw [← Program.lines_eval, lines_mkProgram, Line.eval]
    simp [linesFO, BoundedFormula.Realize]
  | equal t₁ t₂ =>
    refine ⟨fun g => depths_mkProgram_le _ _ (fun _ => 1)
        (fun g => by
          dsimp only [linesFO]
          by_cases h : foTermVal t₁ g.val n = foTermVal t₂ g.val n
          · rw [ite_eq_left h]; exact ⟨by omega, fun a => Fin.elim0 a⟩
          · rw [ite_eq_right h]; exact ⟨by omega, fun a => Fin.elim0 a⟩) g,
      fun g => by
        rw [lines_mkProgram, Line.mapWires_op]; dsimp only [linesFO]
        split_ifs <;> exact Nat.zero_le _,
      fun idx hidx => ?_⟩
    have h0idx : (foBlocks (.equal t₁ t₂ : emptyOrdLang.BoundedFormula (Fin r) _) - 1) *
        foStride A n + idx = idx := by dsimp [foBlocks]; omega
    simp only [h0idx]
    change (mkProgram _ _).eval Unbounded.interpretation zeroInp _ = true ↔ _
    rw [← Program.lines_eval, lines_mkProgram, Line.eval]
    simp only [Line.mapWires_op, linesFO, BoundedFormula.Realize]
    have h1 := foTermVal_eq_realize t₁ idx n
    have h2 := foTermVal_eq_realize t₂ idx n
    by_cases heq : foTermVal t₁ idx n = foTermVal t₂ idx n
    · rw [ite_eq_left heq, Unbounded.interpretation_and]
      have hre : t₁.realize (Sum.elim (decodeFree r idx n) (decodeBound r _ idx n)) =
          t₂.realize (Sum.elim (decodeFree r idx n) (decodeBound r _ idx n)) :=
        Fin.ext (by rw [← h1, ← h2, heq])
      simp [hre]
    · rw [ite_eq_right heq, Unbounded.interpretation_or]
      have hne : t₁.realize (Sum.elim (decodeFree r idx n) (decodeBound r _ idx n)) ≠
          t₂.realize (Sum.elim (decodeFree r idx n) (decodeBound r _ idx n)) := by
        intro h; exact heq (by rw [h1, h2, h])
      simp [hne]
  | rel R ts =>
    rcases R with R | (_ | _)
    · exact R.elim
    · refine ⟨fun g => depths_mkProgram_le _ _ (fun _ => 1)
          (fun g => by
            dsimp only [linesFO]
            by_cases h : foTermVal (ts 0) g.val n ≤ foTermVal (ts 1) g.val n
            · rw [ite_eq_left h]; exact ⟨by omega, fun a => Fin.elim0 a⟩
            · rw [ite_eq_right h]; exact ⟨by omega, fun a => Fin.elim0 a⟩) g,
        fun g => by
          rw [lines_mkProgram, Line.mapWires_op]; dsimp only [linesFO]
          split_ifs <;> exact Nat.zero_le _,
        fun idx hidx => ?_⟩
      have h0idx : (foBlocks (.rel (.inr .le) ts : emptyOrdLang.BoundedFormula (Fin r) _) - 1) *
          foStride A n + idx = idx := by dsimp [foBlocks]; omega
      simp only [h0idx]
      change (mkProgram _ _).eval Unbounded.interpretation zeroInp _ = true ↔ _
      rw [← Program.lines_eval, lines_mkProgram, Line.eval]
      simp only [Line.mapWires_op, linesFO]
      have h0 := foTermVal_eq_realize (ts 0) idx n
      have h1 := foTermVal_eq_realize (ts 1) idx n
      have hrel : (BoundedFormula.rel (L := emptyOrdLang)
          (Sum.inr Logic.FO.Ordered.NumericRelation.le) ts).Realize
          (decodeFree r idx n) (decodeBound r _ idx n) ↔
          foTermVal (ts 0) idx n ≤ foTermVal (ts 1) idx n := by
        change (ts 0).realize (Sum.elim (decodeFree r idx n) (decodeBound r _ idx n)) ≤
          (ts 1).realize (Sum.elim (decodeFree r idx n) (decodeBound r _ idx n)) ↔ _
        rw [Fin.le_def, ← h0, ← h1]
      rw [hrel]
      by_cases hle : foTermVal (ts 0) idx n ≤ foTermVal (ts 1) idx n
      · rw [ite_eq_left hle, Unbounded.interpretation_and]; simp [hle]
      · rw [ite_eq_right hle, Unbounded.interpretation_or]; simp [hle]
    · refine ⟨fun g => depths_mkProgram_le _ _ (fun _ => 1)
          (fun g => by
            dsimp only [linesFO]
            by_cases h : (foTermVal (ts 0) g.val n).testBit (foTermVal (ts 1) g.val n) = true
            · rw [ite_eq_left h]; exact ⟨by omega, fun a => Fin.elim0 a⟩
            · rw [ite_eq_right h]; exact ⟨by omega, fun a => Fin.elim0 a⟩) g,
        fun g => by
          rw [lines_mkProgram, Line.mapWires_op]; dsimp only [linesFO]
          split_ifs <;> exact Nat.zero_le _,
        fun idx hidx => ?_⟩
      have h0idx : (foBlocks (.rel (.inr .bit) ts : emptyOrdLang.BoundedFormula (Fin r) _) - 1) *
          foStride A n + idx = idx := by dsimp [foBlocks]; omega
      simp only [h0idx]
      change (mkProgram _ _).eval Unbounded.interpretation zeroInp _ = true ↔ _
      rw [← Program.lines_eval, lines_mkProgram, Line.eval]
      simp only [Line.mapWires_op, linesFO]
      have h0 := foTermVal_eq_realize (ts 0) idx n
      have h1 := foTermVal_eq_realize (ts 1) idx n
      have hrel : (BoundedFormula.rel (L := emptyOrdLang)
          (Sum.inr Logic.FO.Ordered.NumericRelation.bit) ts).Realize
          (decodeFree r idx n) (decodeBound r _ idx n) ↔
          (foTermVal (ts 0) idx n).testBit (foTermVal (ts 1) idx n) = true := by
        change ((ts 0).realize (Sum.elim (decodeFree r idx n) (decodeBound r _ idx n))).val.testBit
          ((ts 1).realize (Sum.elim (decodeFree r idx n) (decodeBound r _ idx n))).val = true ↔ _
        rw [← h0, ← h1]
      rw [hrel]
      by_cases htb : (foTermVal (ts 0) idx n).testBit (foTermVal (ts 1) idx n) = true
      · rw [ite_eq_left htb, Unbounded.interpretation_and]; simp [htb]
      · rw [ite_eq_right htb, Unbounded.interpretation_or]; simp [htb]
  | @imp m φ₁ φ₂ ih₁ ih₂ =>
    have hA₁ : r + m + foQuantDepth φ₁ ≤ A := by simp only [foQuantDepth] at hA; omega
    have hA₂ : r + m + foQuantDepth φ₂ ≤ A := by simp only [foQuantDepth] at hA; omega
    obtain ⟨hD₁, hAr₁, hTr₁⟩ := ih₁ hA₁
    obtain ⟨hD₂, hAr₂, hTr₂⟩ := ih₂ hA₂
    set W := foStride A n
    set B₁ := foBlocks φ₁
    set B₂ := foBlocks φ₂
    set S := foBlocks (φ₁.imp φ₂) * W
    have hSeq : S = (B₁ + B₂ + 2) * W := rfl
    have hSeq' : (B₁ + B₂ + 2) * W = B₁ * W + B₂ * W + W + W := by ring
    have hS_def : foBlocks (φ₁.imp φ₂) * foStride A n = B₁ * W + B₂ * W + W + W :=
      hSeq.trans hSeq'
    have hB₁W : B₁ * W = foBlocks φ₁ * foStride A n := rfl
    have hB₂W : B₂ * W = foBlocks φ₂ * foStride A n := rfl
    have hB₁₂W : (B₁ + B₂) * W = B₁ * W + B₂ * W := add_mul B₁ B₂ W
    have hB₁₂W' : (foBlocks φ₁ + foBlocks φ₂) * foStride A n = B₁ * W + B₂ * W := hB₁₂W
    have hB₁₂1W : (B₁ + B₂ + 1) * W = B₁ * W + B₂ * W + W := by ring
    have hB₁₂1W' : (foBlocks φ₁ + foBlocks φ₂ + 1) * foStride A n = B₁ * W + B₂ * W + W := hB₁₂1W
    have hSub₁ : (∀ j : Fin (B₁ * W),
        (mkProgram S (linesFO A (φ₁.imp φ₂) hA n)).trace Unbounded.interpretation zeroInp
          (.gate ⟨0 + j.val, by have := j.isLt; omega⟩) =
        (mkProgram (B₁ * W) (linesFO A φ₁ hA₁ n)).trace Unbounded.interpretation zeroInp
          (.gate j)) ∧
        (∀ j : Fin (B₁ * W),
          (mkProgram S (linesFO A (φ₁.imp φ₂) hA n)).depths
            ⟨0 + j.val, by have := j.isLt; omega⟩ ≤
          0 + (mkProgram (B₁ * W) (linesFO A φ₁ hA₁ n)).depths j) := by
      have hLine1 : ∀ (j : Fin (B₁ * W)),
          linesFO A (φ₁.imp φ₂) hA n ⟨0 + j.val, by have := j.isLt; omega⟩ =
            linesFO A φ₁ hA₁ n ⟨0 + j.val, by have := j.isLt; omega⟩ := fun j => by
        dsimp only [linesFO]; exact dite_eq_left (by have := j.isLt; omega)
      have hop : ∀ j : Fin (B₁ * W),
          (linesFO A (φ₁.imp φ₂) hA n ⟨0 + j.val, by have := j.isLt; omega⟩).op =
            ((mkProgram (B₁ * W) (linesFO A φ₁ hA₁ n)).lines j).op := fun j => by
        rw [hLine1 j, lines_mkProgram, Line.mapWires_op]
        have hstep : ∀ (kv : ℕ) (h : kv < B₁ * W), kv = j.val →
            (linesFO A φ₁ hA₁ n ⟨kv, h⟩).op = (linesFO A φ₁ hA₁ n j).op := by
          intro kv h hkv; rcases j with ⟨jv, hjv⟩; dsimp only at hkv; subst hkv; rfl
        exact hstep (0 + j.val) (by have := j.isLt; omega) (Nat.zero_add j.val)
      have hIn : ∀ (j : Fin (B₁ * W))
          (a : Fin ((linesFO A (φ₁.imp φ₂) hA n ⟨0 + j.val, by have := j.isLt; omega⟩).op.arity))
          (i : Fin (0 * n)),
          ((mkProgram (B₁ * W) (linesFO A φ₁ hA₁ n)).lines j).wires
            (Fin.cast (congrArg Unbounded.Op.arity (hop j)) a) = .input i →
          (linesFO A (φ₁.imp φ₂) hA n ⟨0 + j.val, by have := j.isLt; omega⟩).wires a =
            wireCastLE (Nat.le_add_right 0 j.val) (.input i : Wire (0 * n) 0) :=
        fun _ _ i _ => Fin.elim0 (Fin.cast (by omega) i)
      have hGt : ∀ (j : Fin (B₁ * W))
          (a : Fin ((linesFO A (φ₁.imp φ₂) hA n ⟨0 + j.val, by have := j.isLt; omega⟩).op.arity))
          (m : Fin (B₁ * W)),
          ((mkProgram (B₁ * W) (linesFO A φ₁ hA₁ n)).lines j).wires
            (Fin.cast (congrArg Unbounded.Op.arity (hop j)) a) = .gate m →
          ∃ hlt : 0 + m.val < 0 + j.val,
            (linesFO A (φ₁.imp φ₂) hA n ⟨0 + j.val, by have := j.isLt; omega⟩).wires a =
              .gate ⟨0 + m.val, hlt⟩ := fun j a m hw => by
        have hstep : ∀ (kv : ℕ) (h1 : kv < S) (h2 : kv < B₁ * W) (hkv : kv = j.val)
            (hEq : linesFO A (φ₁.imp φ₂) hA n ⟨kv, h1⟩ = linesFO A φ₁ hA₁ n ⟨kv, h2⟩)
            (hop' : (linesFO A (φ₁.imp φ₂) hA n ⟨kv, h1⟩).op =
              ((mkProgram (B₁ * W) (linesFO A φ₁ hA₁ n)).lines j).op)
            (a' : Fin (linesFO A (φ₁.imp φ₂) hA n ⟨kv, h1⟩).op.arity),
            ((mkProgram (B₁ * W) (linesFO A φ₁ hA₁ n)).lines j).wires
              (Fin.cast (congrArg Unbounded.Op.arity hop') a') = .gate m →
            ∃ hlt : 0 + m.val < kv,
              (linesFO A (φ₁.imp φ₂) hA n ⟨kv, h1⟩).wires a' = .gate ⟨0 + m.val, hlt⟩ := by
          intro kv h1 h2 hkv hEq hop' a' hw'
          rcases j with ⟨jv, hjv⟩; dsimp only at hkv; subst hkv
          rw [line_wires_of_eq hEq a']
          have hl := lines_mkProgram (B₁ * W) (linesFO A φ₁ hA₁ n) ⟨kv, hjv⟩
          have hwc : ((mkProgram (B₁ * W) (linesFO A φ₁ hA₁ n)).lines ⟨kv, hjv⟩).wires
              (Fin.cast (congrArg Unbounded.Op.arity hop') a') =
              wireCastLE (Nat.le_of_lt hjv)
                ((linesFO A φ₁ hA₁ n ⟨kv, h2⟩).wires
                  (Fin.cast (congrArg Unbounded.Op.arity (congrArg Line.op hEq)) a')) := by
            rw [line_wires_of_eq hl]; rfl
          rw [hwc] at hw'
          cases hw0 : (linesFO A φ₁ hA₁ n ⟨kv, h2⟩).wires
              (Fin.cast (congrArg Unbounded.Op.arity (congrArg Line.op hEq)) a') with
          | input i => exact Fin.elim0 (Fin.cast (by omega) i)
          | gate g' =>
            simp only [hw0, wireCastLE_gate] at hw'; cases hw'
            exact ⟨by have := g'.isLt; dsimp only at this ⊢; omega, by simp⟩
        exact hstep (0 + j.val) (by have := j.isLt; omega) (by have := j.isLt; omega)
          (Nat.zero_add j.val) (hLine1 j) (hop j) a hw
      exact ⟨trace_mkProgram_subblock Unbounded.interpretation zeroInp _ _ 0
          (by omega) Wire.input zeroInp (fun _ => rfl) hop hIn hGt,
        depths_mkProgram_subblock_le _ _ 0 0 (by omega) Wire.input (fun _ => le_rfl) hop hIn hGt⟩
    have hSub₂ : (∀ j : Fin (B₂ * W),
        (mkProgram S (linesFO A (φ₁.imp φ₂) hA n)).trace Unbounded.interpretation zeroInp
          (.gate ⟨B₁ * W + j.val, by have := j.isLt; omega⟩) =
        (mkProgram (B₂ * W) (linesFO A φ₂ hA₂ n)).trace Unbounded.interpretation zeroInp
          (.gate j)) ∧
        (∀ j : Fin (B₂ * W),
          (mkProgram S (linesFO A (φ₁.imp φ₂) hA n)).depths
            ⟨B₁ * W + j.val, by have := j.isLt; omega⟩ ≤
          0 + (mkProgram (B₂ * W) (linesFO A φ₂ hA₂ n)).depths j) := by
      have hLine2 : ∀ (j : Fin (B₂ * W)),
          linesFO A (φ₁.imp φ₂) hA n ⟨B₁ * W + j.val, by have := j.isLt; omega⟩ =
            (linesFO A φ₂ hA₂ n ⟨B₁ * W + j.val - B₁ * W, by have := j.isLt; omega⟩).mapWires
              (shiftGateWire (B₁ * W) (by dsimp only; omega)) := fun j => by
        dsimp only [linesFO]
        rw [dite_eq_right (by omega), dite_eq_left (by have := j.isLt; omega)]
      have hop : ∀ j : Fin (B₂ * W),
          (linesFO A (φ₁.imp φ₂) hA n ⟨B₁ * W + j.val, by have := j.isLt; omega⟩).op =
            ((mkProgram (B₂ * W) (linesFO A φ₂ hA₂ n)).lines j).op := fun j => by
        rw [hLine2 j, lines_mkProgram, Line.mapWires_op, Line.mapWires_op]
        have hstep : ∀ (kv : ℕ) (h : kv < B₂ * W), kv = j.val →
            (linesFO A φ₂ hA₂ n ⟨kv, h⟩).op = (linesFO A φ₂ hA₂ n j).op := by
          intro kv h hkv; rcases j with ⟨jv, hjv⟩; dsimp only at hkv; subst hkv; rfl
        exact hstep (B₁ * W + j.val - B₁ * W) (by omega) (Nat.add_sub_cancel_left _ _)
      have hIn : ∀ (j : Fin (B₂ * W))
          (a : Fin ((linesFO A (φ₁.imp φ₂) hA n ⟨B₁ * W +
            j.val, by have := j.isLt; omega⟩).op.arity)) (i : Fin (0 * n)),
          ((mkProgram (B₂ * W) (linesFO A φ₂ hA₂ n)).lines j).wires
            (Fin.cast (congrArg Unbounded.Op.arity (hop j)) a) = .input i →
          (linesFO A (φ₁.imp φ₂) hA n ⟨B₁ * W + j.val, by have := j.isLt; omega⟩).wires a =
            wireCastLE (Nat.le_add_right (B₁ * W) j.val)
              (.input i : Wire (0 * n) (B₁ * W)) :=
        fun _ _ i _ => Fin.elim0 (Fin.cast (by omega) i)
      have hGt : ∀ (j : Fin (B₂ * W))
          (a : Fin ((linesFO A (φ₁.imp φ₂) hA n ⟨B₁ * W +
            j.val, by have := j.isLt; omega⟩).op.arity)) (m : Fin (B₂ * W)),
          ((mkProgram (B₂ * W) (linesFO A φ₂ hA₂ n)).lines j).wires
            (Fin.cast (congrArg Unbounded.Op.arity (hop j)) a) = .gate m →
          ∃ hlt : B₁ * W + m.val < B₁ * W + j.val,
            (linesFO A (φ₁.imp φ₂) hA n ⟨B₁ * W + j.val, by have := j.isLt; omega⟩).wires a =
              .gate ⟨B₁ * W + m.val, hlt⟩ := fun j a m hw => by
        have hstep : ∀ (kv : ℕ) (hge : B₁ * W ≤ kv) (h1 : kv < S) (h2 : kv - B₁ * W < B₂ * W)
            (hkv : kv - B₁ * W = j.val)
            (hEq : linesFO A (φ₁.imp φ₂) hA n ⟨kv, h1⟩ =
              (linesFO A φ₂ hA₂ n ⟨kv - B₁ * W, h2⟩).mapWires
                (shiftGateWire (B₁ * W) (by dsimp only; omega)))
            (hop' : (linesFO A (φ₁.imp φ₂) hA n ⟨kv, h1⟩).op =
              ((mkProgram (B₂ * W) (linesFO A φ₂ hA₂ n)).lines j).op)
            (a' : Fin (linesFO A (φ₁.imp φ₂) hA n ⟨kv, h1⟩).op.arity),
            ((mkProgram (B₂ * W) (linesFO A φ₂ hA₂ n)).lines j).wires
              (Fin.cast (congrArg Unbounded.Op.arity hop') a') = .gate m →
            ∃ hlt : B₁ * W + m.val < kv,
              (linesFO A (φ₁.imp φ₂) hA n ⟨kv, h1⟩).wires a' = .gate ⟨B₁ * W + m.val, hlt⟩ := by
          intro kv hge h1 h2 hkv hEq hop' a' hw'
          rcases j with ⟨jv, hjv⟩; dsimp only at hkv; subst hkv
          rw [line_wires_of_eq hEq a']
          have hl := lines_mkProgram (B₂ * W) (linesFO A φ₂ hA₂ n) ⟨kv - B₁ * W, hjv⟩
          have hwc : ((mkProgram (B₂ * W) (linesFO A φ₂ hA₂ n)).lines ⟨kv - B₁ * W, hjv⟩).wires
              (Fin.cast (congrArg Unbounded.Op.arity hop') a') =
              wireCastLE (Nat.le_of_lt hjv)
                ((linesFO A φ₂ hA₂ n ⟨kv - B₁ * W, h2⟩).wires
                  (Fin.cast (congrArg Unbounded.Op.arity (congrArg Line.op hEq)) a')) := by
            rw [line_wires_of_eq hl]; rfl
          rw [hwc] at hw'
          cases hw0 : (linesFO A φ₂ hA₂ n ⟨kv - B₁ * W, h2⟩).wires
              (Fin.cast (congrArg Unbounded.Op.arity (congrArg Line.op hEq)) a') with
          | input i => exact Fin.elim0 (Fin.cast (by omega) i)
          | gate g' =>
            simp only [hw0, wireCastLE_gate] at hw'; cases hw'
            refine ⟨by have := g'.isLt; dsimp only at this ⊢; omega, ?_⟩
            dsimp only [Line.mapWires, Function.comp_apply]; rw [hw0]; rfl
        exact hstep (B₁ * W + j.val) (Nat.le_add_right _ _) (by have := j.isLt; omega)
          (by have := j.isLt; omega) (Nat.add_sub_cancel_left _ _) (hLine2 j) (hop j) a hw
      exact ⟨trace_mkProgram_subblock Unbounded.interpretation zeroInp _ _ (B₁ * W)
          (by omega) Wire.input zeroInp (fun _ => rfl) hop hIn hGt,
        depths_mkProgram_subblock_le _ _ (B₁ * W) 0 (by omega) Wire.input
          (fun _ => le_rfl) hop hIn hGt⟩
    have hDepAt : ∀ g : Fin S,
        (mkProgram S (linesFO A (φ₁.imp φ₂) hA n)).depths g =
          ((mkProgram S (linesFO A (φ₁.imp φ₂) hA n)).lines g).depth
            (mkProgram S (linesFO A (φ₁.imp φ₂) hA n)).wireDepths :=
      program_depths_eq (mkProgram S (linesFO A (φ₁.imp φ₂) hA n))
    have hNotDep : ∀ idx (hidx : idx < W),
        (mkProgram S (linesFO A (φ₁.imp φ₂) hA n)).depths
          ⟨(B₁ + B₂) * W + idx, by rw [add_mul]; omega⟩ ≤ foDepthBound φ₁ + 1 := by
      intro idx hidx
      rw [hDepAt, lines_mkProgram]
      have hL : linesFO A (φ₁.imp φ₂) hA n ⟨(B₁ + B₂) * W + idx, by rw [add_mul]; omega⟩ =
          ⟨.not, fun _ => .gate ⟨(B₁ - 1) * W + idx, by
            have hp := foBlocks_pos φ₁
            have hW : (B₁ - 1 + 1) * W = B₁ * W := by rw [Nat.sub_add_cancel hp]
            rw [Nat.succ_mul] at hW; dsimp only; omega⟩⟩ := by
        dsimp only [linesFO]
        rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
        dsimp only [B₁, B₂, W]; simp only [Nat.add_sub_cancel_left]
      rw [foLineDepth_congr _ _ hL]
      dsimp only [Line.depth, Line.mapWires_op, Line.mapWires_wires]
      refine Nat.add_le_add_right
        (foldl_max_le _ 0 (foDepthBound φ₁) (Nat.zero_le _) fun _ => ?_) 1
      have hp := foBlocks_pos φ₁
      have hW : (B₁ - 1 + 1) * W = B₁ * W := by rw [Nat.sub_add_cancel hp]
      rw [Nat.succ_mul] at hW
      have h1 := (hSub₁.2 ⟨(B₁ - 1) * W + idx, by omega⟩).trans (by
        simpa using hD₁ ⟨(B₁ - 1) * W + idx, by omega⟩)
      simpa [Program.wireDepths] using h1
    refine ⟨fun g => ?_, fun g => ?_, fun idx hidx => ?_⟩
    · by_cases h1 : g.val < B₁ * W
      · have := (hSub₁.2 ⟨g.val, h1⟩).trans (by simpa using hD₁ ⟨g.val, h1⟩)
        dsimp only [foDepthBound]; simpa using this.trans (by omega)
      · by_cases h2 : g.val < (B₁ + B₂) * W
        · have hsub := (hSub₂.2 ⟨g.val - B₁ * W, by rw [add_mul] at h2; omega⟩).trans
            (by simpa using hD₂ ⟨g.val - B₁ * W, by rw [add_mul] at h2; omega⟩)
          have hidx_eq : B₁ * W + (g.val - B₁ * W) = g.val := by omega
          simp only [hidx_eq] at hsub
          dsimp only [foDepthBound]; exact hsub.trans (by omega)
        · by_cases h3 : g.val < (B₁ + B₂ + 1) * W
          · have hlt : g.val - (B₁ + B₂) * W < W := by rw [add_mul, one_mul] at h3; omega
            have hn := hNotDep (g.val - (B₁ + B₂) * W) hlt
            have hidx_eq : (B₁ + B₂) * W + (g.val - (B₁ + B₂) * W) = g.val := by omega
            simp only [hidx_eq] at hn
            dsimp only [foDepthBound]; exact hn.trans (by omega)
          · rw [hDepAt, lines_mkProgram]
            have hlt : g.val - (B₁ + B₂ + 1) * W < W := by
              have hg : g.val < (B₁ + B₂ + 2) * W := g.isLt
              have hW : (B₁ + B₂ + 2) * W = (B₁ + B₂ + 1) * W + W := by ring
              omega
            have hL : linesFO A (φ₁.imp φ₂) hA n g =
                ⟨.or 2, fun a =>
                  if a.val = 0 then
                    .gate ⟨(B₁ + B₂) * W + (g.val - (B₁ + B₂ + 1) * W), by
                      rw [add_mul, one_mul] at h3; omega⟩
                  else
                    .gate ⟨(B₁ + B₂ - 1) * W + (g.val - (B₁ + B₂ + 1) * W), by
                      have hp₂ := foBlocks_pos φ₂
                      have hW : (B₁ + B₂ - 1 + 1) * W = (B₁ + B₂) * W := by
                        rw [Nat.sub_add_cancel (by omega)]
                      rw [Nat.succ_mul] at hW; rw [add_mul, one_mul] at h3; omega⟩⟩ := by
              dsimp only [linesFO]
              rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3]
            rw [foLineDepth_congr _ _ hL]
            dsimp only [Line.depth, Line.mapWires_op, Line.mapWires_wires, foDepthBound]
            refine Nat.add_le_add_right
              (foldl_max_le _ 0 (max (foDepthBound φ₁) (foDepthBound φ₂) + 1)
                (Nat.zero_le _) fun a => ?_) 1
            split_ifs
            · exact (hNotDep _ hlt).trans (by omega)
            · have hp₂ := foBlocks_pos φ₂
              have hW : (B₂ - 1 + 1) * W = B₂ * W := by rw [Nat.sub_add_cancel hp₂]
              rw [Nat.succ_mul] at hW
              have h2' := (hSub₂.2 ⟨(B₂ - 1) * W + (g.val - (B₁ + B₂ + 1) * W), by omega⟩).trans
                (by simpa using hD₂ ⟨(B₂ - 1) * W + (g.val - (B₁ + B₂ + 1) * W), by omega⟩)
              have heq : B₁ * W + ((B₂ - 1) * W + (g.val - (B₁ + B₂ + 1) * W)) =
                  (B₁ + B₂ - 1) * W + (g.val - (B₁ + B₂ + 1) * W) := by
                rw [← add_assoc, ← add_mul, show B₁ + (B₂ - 1) = B₁ + B₂ - 1 by omega]
              simp only [heq] at h2'
              simpa [Program.wireDepths] using h2'.trans (by omega)
    · rw [lines_mkProgram, Line.mapWires_op]; dsimp only [linesFO]
      by_cases h1 : g.val < B₁ * W
      · rw [dite_eq_left h1]
        have := hAr₁ ⟨g.val, h1⟩; rw [lines_mkProgram, Line.mapWires_op] at this; exact this
      · rw [dite_eq_right h1]
        by_cases h2 : g.val < (B₁ + B₂) * W
        · rw [dite_eq_left h2]
          have := hAr₂ ⟨g.val - B₁ * W, by rw [add_mul] at h2; omega⟩
          rw [lines_mkProgram, Line.mapWires_op] at this; exact this
        · rw [dite_eq_right h2]
          by_cases h3 : g.val < (B₁ + B₂ + 1) * W
          · rw [dite_eq_left h3]; have := foDom_ge_512 n; simp only [Unbounded.Op.arity]; omega
          · rw [dite_eq_right h3]; have := foDom_ge_512 n; simp only [Unbounded.Op.arity]; omega
    · have hNotVal : (mkProgram S (linesFO A (φ₁.imp φ₂) hA n)).trace
          Unbounded.interpretation zeroInp (.gate ⟨(B₁ + B₂) * W + idx, by omega⟩) = true ↔
          ¬φ₁.Realize (decodeFree r idx n) (decodeBound r m idx n) := by
        change (mkProgram S (linesFO A (φ₁.imp φ₂) hA n)).eval Unbounded.interpretation zeroInp
          ⟨(B₁ + B₂) * W + idx, _⟩ = true ↔ _
        rw [← Program.lines_eval, lines_mkProgram]
        have hL : linesFO A (φ₁.imp φ₂) hA n ⟨(B₁ + B₂) * W + idx, by omega⟩ =
            ⟨.not, fun _ => .gate ⟨(B₁ - 1) * W + idx, by
              have hp := foBlocks_pos φ₁
              have hW : (B₁ - 1 + 1) * W = B₁ * W := by rw [Nat.sub_add_cancel hp]
              rw [Nat.succ_mul] at hW; dsimp only; omega⟩⟩ := by
          dsimp only [linesFO]
          rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
          dsimp only [B₁, B₂, W]; simp only [Nat.add_sub_cancel_left]
        rw [foLineEval_congr _ _ _ hL]
        dsimp only [Line.eval, Line.mapWires_op, Line.mapWires_wires]
        simp only [Unbounded.interpretation_not]
        have hp := foBlocks_pos φ₁
        have hW : (B₁ - 1 + 1) * W = B₁ * W := by rw [Nat.sub_add_cancel hp]
        rw [Nat.succ_mul] at hW
        have ht1 := hSub₁.1 ⟨(B₁ - 1) * W + idx, by omega⟩
        simp only [zero_add] at ht1
        change (!(mkProgram S (linesFO A (φ₁.imp φ₂) hA n)).trace Unbounded.interpretation zeroInp
          (.gate ⟨(B₁ - 1) * W + idx, _⟩)) = true ↔ _
        rw [ht1, Bool.not_eq_true', ← Bool.not_eq_true, hTr₁ idx hidx]
      have hVal₂ : (mkProgram S (linesFO A (φ₁.imp φ₂) hA n)).trace
          Unbounded.interpretation zeroInp
          (.gate ⟨(B₁ + B₂ - 1) * W + idx, by
            have hp₂ := foBlocks_pos φ₂
            have hW : (B₁ + B₂ - 1 + 1) * W = (B₁ + B₂) * W := by rw [Nat.sub_add_cancel (by omega)]
            rw [Nat.succ_mul] at hW; omega⟩) = true ↔
          φ₂.Realize (decodeFree r idx n) (decodeBound r m idx n) := by
        have hp₂ := foBlocks_pos φ₂
        have hW : (B₂ - 1 + 1) * W = B₂ * W := by rw [Nat.sub_add_cancel hp₂]
        rw [Nat.succ_mul] at hW
        have ht2 := hSub₂.1 ⟨(B₂ - 1) * W + idx, by omega⟩
        have heq : B₁ * W + ((B₂ - 1) * W + idx) = (B₁ + B₂ - 1) * W + idx := by
          have : B₁ + (B₂ - 1) = B₁ + B₂ - 1 := by omega
          rw [← this, add_mul]; omega
        simp only [heq] at ht2
        rw [ht2, hTr₂ idx hidx]
      have hidx_top : (foBlocks (φ₁.imp φ₂) - 1) * foStride A n + idx =
        (B₁ + B₂ + 1) * W + idx := by
        dsimp only [foBlocks, B₁, B₂, W]
        rw [show foBlocks φ₁ + foBlocks φ₂ + 2 - 1 = foBlocks φ₁ + foBlocks φ₂ + 1 by omega]
      simp only [hidx_top]
      change (mkProgram S (linesFO A (φ₁.imp φ₂) hA n)).eval Unbounded.interpretation zeroInp
        ⟨(B₁ + B₂ + 1) * W + idx, _⟩ = true ↔ _
      rw [← Program.lines_eval, lines_mkProgram]
      have hL : linesFO A (φ₁.imp φ₂) hA n ⟨(B₁ + B₂ + 1) * W + idx, by omega⟩ =
          ⟨.or 2, fun a =>
            if a.val = 0 then
              .gate ⟨(B₁ + B₂) * W + idx, by dsimp only; omega⟩
            else
              .gate ⟨(B₁ + B₂ - 1) * W + idx, by
                have hp₂ := foBlocks_pos φ₂
                have hW : (B₁ + B₂ - 1 + 1) * W = (B₁ + B₂) * W := by
                  rw [Nat.sub_add_cancel (by omega)]
                rw [Nat.succ_mul] at hW; dsimp only; omega⟩⟩ := by
        dsimp only [linesFO]
        rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]
        dsimp only [B₁, B₂, W]; simp only [Nat.add_sub_cancel_left]
      rw [foLineEval_congr _ _ _ hL, Line.eval]
      dsimp only [Line.mapWires]
      rw [Unbounded.interpretation_or]
      simp only [BoundedFormula.Realize, decide_eq_true_eq, Fin.exists_fin_two,
        Function.comp_apply, Fin.val_zero, Fin.val_one, ↓reduceIte, Nat.one_ne_zero]
      have h0 : Wire.elim zeroInp
          ((mkProgram S (linesFO A (φ₁.imp φ₂) hA n)).eval Unbounded.interpretation zeroInp)
          (wireCastLE (Nat.le_of_lt (show (B₁ + B₂ + 1) * W + idx < S by omega))
            (.gate ⟨(B₁ + B₂) * W + idx, by omega⟩)) =
          (mkProgram S (linesFO A (φ₁.imp φ₂) hA n)).trace Unbounded.interpretation zeroInp
            (.gate ⟨(B₁ + B₂) * W + idx, by omega⟩) := rfl
      have h1 : Wire.elim zeroInp
          ((mkProgram S (linesFO A (φ₁.imp φ₂) hA n)).eval Unbounded.interpretation zeroInp)
          (wireCastLE (Nat.le_of_lt (show (B₁ + B₂ + 1) * W + idx < S by omega))
            (.gate ⟨(B₁ + B₂ - 1) * W + idx, by
              have hp₂ := foBlocks_pos φ₂
              have hW : (B₁ + B₂ - 1 + 1) * W = (B₁ + B₂) * W := by
                rw [Nat.sub_add_cancel (by omega)]
              rw [Nat.succ_mul] at hW; omega⟩)) =
          (mkProgram S (linesFO A (φ₁.imp φ₂) hA n)).trace Unbounded.interpretation zeroInp
            (.gate ⟨(B₁ + B₂ - 1) * W + idx, by
              have hp₂ := foBlocks_pos φ₂
              have hW : (B₁ + B₂ - 1 + 1) * W = (B₁ + B₂) * W := by
                rw [Nat.sub_add_cancel (by omega)]
              rw [Nat.succ_mul] at hW; omega⟩) := rfl
      rw [h0, h1, hNotVal, hVal₂]
      by_cases hφ₁ : φ₁.Realize (decodeFree r idx n) (decodeBound r m idx n) <;> simp [hφ₁]
  | @all k φ₁ ih₁ =>
    exact fo_depth_and_trace_all A φ₁ hA n (ih₁ (by simp only [foQuantDepth] at hA; omega))

/-- Linear-time direct-connection computability for the compiled `FO(≤, BIT)` circuit family. -/
theorem fo_dcl (A : ℕ) {r k : ℕ}
    (φ : emptyOrdLang.BoundedFormula (Fin r) k) (hA : r + k + foQuantDepth φ ≤ A) :
    let C : ∀ n, Circuit Unbounded.signature (0 * n) (foStride A n) := fun n =>
      ⟨mkProgram (foBlocks φ * foStride A n) (linesFO A φ hA n),
       fun idx => .gate ⟨(foBlocks φ - 1) * foStride A n + idx.val, by
         have hp := foBlocks_pos φ
         have hW : (foBlocks φ - 1 + 1) * foStride A n = foBlocks φ * foStride A n := by
           rw [Nat.sub_add_cancel hp]
         rw [Nat.succ_mul] at hW; omega⟩⟩
    ComputableInDegree (fun q : ℕ × ℕ => circGateKind unboundedOpKind C q.2 q.1)
      (encPair encNat encNat) encNat 1 1 ∧
    ComputableInDegree (fun q : ℕ × ℕ => circGateArity C q.2 q.1)
      (encPair encNat encNat) encNat 1 1 ∧
    ComputableInDegree (fun q : (ℕ × ℕ) × ℕ => circGateWire C q.2 q.1.1 q.1.2)
      (encPair (encPair encNat encNat) encNat) encNat 1 1 := by
  have cid_W : ComputableInDegree (fun n => foStride A n) encNat encNat 1 1 :=
    cid_powTwoMulEll (2 * A) (9 * A)
  have cid_dom : ComputableInDegree foDom encNat encNat 1 1 := cid_powTwoMulEll 2 9
  induction φ with
  | falsum =>
    have hg : ComputableInDegree (fun q : ℕ × ℕ => q.1) (encPair encNat encNat) encNat 1 1 :=
      ComputableInDegree.fst encNat encNat
    have hn : ComputableInDegree (fun q : ℕ × ℕ => q.2) (encPair encNat encNat) encNat 1 1 :=
      ComputableInDegree.snd encNat encNat
    refine ⟨?_, ?_, ?_⟩
    · exact (cid_ite (cid_natLt.comp (hg.prod (cid_W.comp hn)))
        (ComputableInDegree.const 2) (ComputableInDegree.const 0)).mono.of_enc_eq fun ⟨g, n⟩ => by
          congr 1; rw [circGateKind_mkProgram]
          simp only [foBlocks, one_mul]
          by_cases hgW : g < foStride A n <;> simp [hgW, linesFO]
    · exact ((ComputableInDegree.const (encIn := encPair encNat encNat)
          (encMid := encNat) 0).mono).of_enc_eq fun ⟨g, n⟩ => by
        congr 1; rw [circGateArity_mkProgram]; split_ifs <;> rfl
    · exact ((ComputableInDegree.const (encIn := encPair (encPair encNat encNat) encNat)
          (encMid := encNat) 0).mono).of_enc_eq fun ⟨⟨g, a⟩, n⟩ => by
        congr 1; rw [circGateWire_mkProgram]; split_ifs with h1 h2
        · exact absurd h2 (Nat.not_lt_zero _)
        · rfl
        · rfl
  | equal t₁ t₂ =>
    have hg : ComputableInDegree (fun q : ℕ × ℕ => q.1) (encPair encNat encNat) encNat 1 1 :=
      ComputableInDegree.fst encNat encNat
    have hn : ComputableInDegree (fun q : ℕ × ℕ => q.2) (encPair encNat encNat) encNat 1 1 :=
      ComputableInDegree.snd encNat encNat
    have ht1 := cid_foTermVal t₁ hg hn
    have ht2 := cid_foTermVal t₂ hg hn
    refine ⟨?_, ?_, ?_⟩
    · exact (cid_ite (cid_natLt.comp (hg.prod (cid_W.comp hn)))
        (cid_ite (cid_natEq.comp (ht1.prod ht2)) (ComputableInDegree.const 1)
          (ComputableInDegree.const 2))
        (ComputableInDegree.const 0)).mono.of_enc_eq fun q => by
          rcases q with ⟨g, n⟩
          congr 1; dsimp only [Function.comp_apply]; rw [circGateKind_mkProgram]
          have h1m : g < foStride A n ↔ g < foBlocks (.equal t₁ t₂) * foStride A n := by
            dsimp only [foBlocks]; rw [one_mul]
          by_cases hgW : g < foBlocks (.equal t₁ t₂) * foStride A n
          · rw [dite_eq_left hgW, ite_eq_left (decide_eq_true (h1m.mpr hgW))]; dsimp only [linesFO]
            by_cases heq : foTermVal t₁ g n = foTermVal t₂ g n <;> simp [heq]
          · rw [dite_eq_right hgW, ite_eq_right (by simp [h1m.not.mpr hgW])]
    · exact ((ComputableInDegree.const (encIn := encPair encNat encNat)
          (encMid := encNat) 0).mono).of_enc_eq fun ⟨g, n⟩ => by
        congr 1; rw [circGateArity_mkProgram]; dsimp only [linesFO]; split_ifs <;> rfl
    · exact ((ComputableInDegree.const (encIn := encPair (encPair encNat encNat) encNat)
          (encMid := encNat) 0).mono).of_enc_eq fun ⟨⟨g, a⟩, n⟩ => by
        congr 1; rw [circGateWire_mkProgram]; dsimp only [linesFO]
        by_cases hgW : g < foBlocks (.equal t₁ t₂) * foStride A n
        · rw [dite_eq_left hgW]
          by_cases heq : foTermVal t₁ g n = foTermVal t₂ g n <;> simp [heq]
        · rw [dite_eq_right hgW]
  | rel R ts =>
    rcases R with R | (_ | _)
    · exact R.elim
    · have hg : ComputableInDegree (fun q : ℕ × ℕ => q.1) (encPair encNat encNat) encNat 1 1 :=
        ComputableInDegree.fst encNat encNat
      have hn : ComputableInDegree (fun q : ℕ × ℕ => q.2) (encPair encNat encNat) encNat 1 1 :=
        ComputableInDegree.snd encNat encNat
      have ht0 := cid_foTermVal (ts 0) hg hn
      have ht1 := cid_foTermVal (ts 1) hg hn
      refine ⟨?_, ?_, ?_⟩
      · exact (cid_ite (cid_natLt.comp (hg.prod (cid_W.comp hn)))
          (cid_ite (cid_natLe.comp (ht0.prod ht1)) (ComputableInDegree.const 1)
            (ComputableInDegree.const 2))
          (ComputableInDegree.const 0)).mono.of_enc_eq fun q => by
            rcases q with ⟨g, n⟩
            congr 1; dsimp only [Function.comp_apply]; rw [circGateKind_mkProgram]
            have h1m : g < foStride A n ↔
                g < foBlocks (.rel (.inr .le) ts : emptyOrdLang.BoundedFormula (Fin r) _) *
                  foStride A n := by
              dsimp only [foBlocks]; rw [one_mul]
            by_cases hgW :
                g < foBlocks (.rel (.inr .le) ts : emptyOrdLang.BoundedFormula (Fin r) _) *
                  foStride A n
            · rw [dite_eq_left hgW,
              ite_eq_left (decide_eq_true (h1m.mpr hgW))]; dsimp only [linesFO]
              by_cases hle : foTermVal (ts 0) g n ≤ foTermVal (ts 1) g n <;>
                simp [hle]
            · rw [dite_eq_right hgW, ite_eq_right (by simp [h1m.not.mpr hgW])]
      · exact ((ComputableInDegree.const (encIn := encPair encNat encNat)
            (encMid := encNat) 0).mono).of_enc_eq fun ⟨g, n⟩ => by
          congr 1; rw [circGateArity_mkProgram]; dsimp only [linesFO]; split_ifs <;> rfl
      · exact ((ComputableInDegree.const (encIn := encPair (encPair encNat encNat) encNat)
            (encMid := encNat) 0).mono).of_enc_eq fun ⟨⟨g, a⟩, n⟩ => by
          congr 1; rw [circGateWire_mkProgram]; dsimp only [linesFO]
          by_cases hgW : g < foBlocks (.rel (.inr .le) ts) * foStride A n
          · rw [dite_eq_left hgW]
            by_cases hle : foTermVal (ts 0) g n ≤ foTermVal (ts 1) g n <;> simp [hle]
          · rw [dite_eq_right hgW]
    · have hg : ComputableInDegree (fun q : ℕ × ℕ => q.1) (encPair encNat encNat) encNat 1 1 :=
        ComputableInDegree.fst encNat encNat
      have hn : ComputableInDegree (fun q : ℕ × ℕ => q.2) (encPair encNat encNat) encNat 1 1 :=
        ComputableInDegree.snd encNat encNat
      have ht0 := cid_foTermVal (ts 0) hg hn
      have ht1 := cid_foTermVal (ts 1) hg hn
      refine ⟨?_, ?_, ?_⟩
      · exact (cid_ite (cid_natLt.comp (hg.prod (cid_W.comp hn)))
          (cid_ite (cid_natTestBit.comp (ht0.prod ht1)) (ComputableInDegree.const 1)
            (ComputableInDegree.const 2))
          (ComputableInDegree.const 0)).mono.of_enc_eq fun q => by
            rcases q with ⟨g, n⟩
            congr 1; dsimp only [Function.comp_apply]; rw [circGateKind_mkProgram]
            have h1m : g < foStride A n ↔
                g < foBlocks (.rel (.inr .bit) ts : emptyOrdLang.BoundedFormula (Fin r) _) *
                  foStride A n := by
              dsimp only [foBlocks]; rw [one_mul]
            by_cases hgW :
                g < foBlocks (.rel (.inr .bit) ts : emptyOrdLang.BoundedFormula (Fin r) _) *
                  foStride A n
            · rw [dite_eq_left hgW,
              ite_eq_left (decide_eq_true (h1m.mpr hgW))]; dsimp only [linesFO]
              rcases Bool.eq_false_or_eq_true
                ((foTermVal (ts 0) g n).testBit (foTermVal (ts 1) g n)) with htb | htb <;>
                simp [htb]
            · rw [dite_eq_right hgW, ite_eq_right (by simp [h1m.not.mpr hgW])]
      · exact ((ComputableInDegree.const (encIn := encPair encNat encNat)
            (encMid := encNat) 0).mono).of_enc_eq fun ⟨g, n⟩ => by
          congr 1; rw [circGateArity_mkProgram]; dsimp only [linesFO]; split_ifs <;> rfl
      · exact ((ComputableInDegree.const (encIn := encPair (encPair encNat encNat) encNat)
            (encMid := encNat) 0).mono).of_enc_eq fun q => by
          rcases q with ⟨⟨g, a⟩, n⟩
          congr 1; dsimp only [Function.comp_apply]; rw [circGateWire_mkProgram]
          by_cases hgW : g < foBlocks (.rel (.inr .bit) ts) * foStride A n
          · rw [dite_eq_left hgW]
            have hLW : ∀ {l₁ l₂ : Line Unbounded.signature (0 * n) g}, l₁ = l₂ →
                (if ha : a < Unbounded.signature.Arity l₁.op then encodeWire (l₁.wires ⟨a, ha⟩)
                  else 0) =
                (if ha : a < Unbounded.signature.Arity l₂.op then encodeWire (l₂.wires ⟨a, ha⟩)
                  else 0) := by intro l₁ l₂ h; subst h; rfl
            by_cases htb : (foTermVal (ts 0) g n).testBit (foTermVal (ts 1) g n) = true
            · rw [hLW (show linesFO A (.rel (.inr .bit) ts) hA n ⟨g, hgW⟩ = ⟨.and 0, Fin.elim0⟩ by
                dsimp only [linesFO]; exact ite_eq_left htb)]; simp
            · rw [hLW (show linesFO A (.rel (.inr .bit) ts) hA n ⟨g, hgW⟩ = ⟨.or 0, Fin.elim0⟩ by
                dsimp only [linesFO]; exact ite_eq_right htb)]; simp
          · rw [dite_eq_right hgW]
  | @imp m φ₁ φ₂ ih₁ ih₂ =>
    have hA₁ : r + m + foQuantDepth φ₁ ≤ A := by simp only [foQuantDepth] at hA; omega
    have hA₂ : r + m + foQuantDepth φ₂ ≤ A := by simp only [foQuantDepth] at hA; omega
    obtain ⟨hk₁, ha₁, hw₁⟩ := ih₁ hA₁
    obtain ⟨hk₂, ha₂, hw₂⟩ := ih₂ hA₂
    set B₁ := foBlocks φ₁
    set B₂ := foBlocks φ₂
    have cB1 : ComputableInDegree (fun n => B₁ * foStride A n) encNat encNat 1 1 :=
      ((cid_constMul B₁).comp cid_W).mono
    have cB12 : ComputableInDegree (fun n => (B₁ + B₂) * foStride A n) encNat encNat 1 1 :=
      ((cid_constMul (B₁ + B₂)).comp cid_W).mono
    have cB121 : ComputableInDegree (fun n => (B₁ + B₂ + 1) * foStride A n) encNat encNat 1 1 :=
      ((cid_constMul (B₁ + B₂ + 1)).comp cid_W).mono
    have cB122 : ComputableInDegree (fun n => (B₁ + B₂ + 2) * foStride A n) encNat encNat 1 1 :=
      ((cid_constMul (B₁ + B₂ + 2)).comp cid_W).mono
    refine ⟨?_, ?_, ?_⟩
    · have hg : ComputableInDegree (fun q : ℕ × ℕ => q.1) (encPair encNat encNat) encNat 1 1 :=
        ComputableInDegree.fst encNat encNat
      have hn : ComputableInDegree (fun q : ℕ × ℕ => q.2) (encPair encNat encNat) encNat 1 1 :=
        ComputableInDegree.snd encNat encNat
      have hfn := cid_ite (cid_natLt.comp (hg.prod (cB122.comp hn)))
        (cid_ite (cid_natLt.comp (hg.prod (cB1.comp hn))) hk₁
          (cid_ite (cid_natLt.comp (hg.prod (cB12.comp hn)))
            (hk₂.comp ((cid_natSub.comp (hg.prod (cB1.comp hn))).prod hn))
            (cid_ite (cid_natLt.comp (hg.prod (cB121.comp hn))) (ComputableInDegree.const 0)
              (ComputableInDegree.const 2))))
        (ComputableInDegree.const 0)
      refine hfn.mono.of_enc_eq fun q => ?_
      rcases q with ⟨g, n⟩
      congr 1; dsimp only [Function.comp_apply]; rw [circGateKind_mkProgram]
      change (if h : g < (B₁ + B₂ + 2) * foStride A n then _ else 0) = _
      by_cases hgS : g < (B₁ + B₂ + 2) * foStride A n
      · rw [dite_eq_left hgS, ite_eq_left (decide_eq_true hgS)]; dsimp only [linesFO]
        by_cases h1 : g < B₁ * foStride A n
        · rw [dite_eq_left h1, ite_eq_left (decide_eq_true h1), circGateKind_mkProgram,
            dite_eq_left h1]
        · rw [dite_eq_right h1, ite_eq_right (by simp [h1])]
          by_cases h2 : g < (B₁ + B₂) * foStride A n
          · rw [dite_eq_left h2, ite_eq_left (decide_eq_true h2), circGateKind_mkProgram,
              dite_eq_left (by rw [add_mul] at h2; dsimp only [B₁, B₂] at h1 h2 ⊢; omega),
              Line.mapWires_op]
          · rw [dite_eq_right h2, ite_eq_right (by simp [h2])]
            by_cases h3 : g < (B₁ + B₂ + 1) * foStride A n
            · rw [dite_eq_left h3, ite_eq_left (decide_eq_true h3)]; rfl
            · rw [dite_eq_right h3, ite_eq_right (by simp [h3])]; rfl
      · rw [dite_eq_right hgS, ite_eq_right (by simp [hgS])]
    · have hg : ComputableInDegree (fun q : ℕ × ℕ => q.1) (encPair encNat encNat) encNat 1 1 :=
        ComputableInDegree.fst encNat encNat
      have hn : ComputableInDegree (fun q : ℕ × ℕ => q.2) (encPair encNat encNat) encNat 1 1 :=
        ComputableInDegree.snd encNat encNat
      have hfn := cid_ite (cid_natLt.comp (hg.prod (cB122.comp hn)))
        (cid_ite (cid_natLt.comp (hg.prod (cB1.comp hn))) ha₁
          (cid_ite (cid_natLt.comp (hg.prod (cB12.comp hn)))
            (ha₂.comp ((cid_natSub.comp (hg.prod (cB1.comp hn))).prod hn))
            (cid_ite (cid_natLt.comp (hg.prod (cB121.comp hn))) (ComputableInDegree.const 1)
              (ComputableInDegree.const 2))))
        (ComputableInDegree.const 0)
      refine hfn.mono.of_enc_eq fun q => ?_
      rcases q with ⟨g, n⟩
      congr 1; dsimp only [Function.comp_apply]; rw [circGateArity_mkProgram]
      change (if h : g < (B₁ + B₂ + 2) * foStride A n then _ else 0) = _
      by_cases hgS : g < (B₁ + B₂ + 2) * foStride A n
      · rw [dite_eq_left hgS, ite_eq_left (decide_eq_true hgS)]; dsimp only [linesFO]
        by_cases h1 : g < B₁ * foStride A n
        · rw [dite_eq_left h1, ite_eq_left (decide_eq_true h1), circGateArity_mkProgram,
            dite_eq_left h1]
        · rw [dite_eq_right h1, ite_eq_right (by simp [h1])]
          by_cases h2 : g < (B₁ + B₂) * foStride A n
          · rw [dite_eq_left h2, ite_eq_left (decide_eq_true h2), circGateArity_mkProgram,
              dite_eq_left (by rw [add_mul] at h2; dsimp only [B₁, B₂] at h1 h2 ⊢; omega),
              Line.mapWires_op]
          · rw [dite_eq_right h2, ite_eq_right (by simp [h2])]
            by_cases h3 : g < (B₁ + B₂ + 1) * foStride A n
            · rw [dite_eq_left h3, ite_eq_left (decide_eq_true h3)]
            · rw [dite_eq_right h3, ite_eq_right (by simp [h3])]
      · rw [dite_eq_right hgS, ite_eq_right (by simp [hgS])]
    · let enc2 := encPair encNat encNat
      let enc3 := encPair enc2 encNat
      have hg : ComputableInDegree (fun x : (ℕ × ℕ) × ℕ => x.1.1) enc3 encNat 1 1 :=
        ((ComputableInDegree.fst encNat encNat).comp (ComputableInDegree.fst enc2 encNat)).mono
      have ha : ComputableInDegree (fun x : (ℕ × ℕ) × ℕ => x.1.2) enc3 encNat 1 1 :=
        ((ComputableInDegree.snd encNat encNat).comp (ComputableInDegree.fst enc2 encNat)).mono
      have hn : ComputableInDegree (fun x : (ℕ × ℕ) × ℕ => x.2) enc3 encNat 1 1 :=
        ComputableInDegree.snd enc2 encNat
      have hg2 := (cid_natSub.comp (hg.prod (cB1.comp hn))).mono (d' := 1) (e' := 1)
      have hbr2 := (cid_ite (cid_natLt.comp (ha.prod (ha₂.comp (hg2.prod hn))))
        (ComputableInDegree.natAdd.comp ((cB1.comp hn).prod (hw₂.comp ((hg2.prod ha).prod hn))))
        (ComputableInDegree.const 0)).mono (d' := 1) (e' := 1)
      have hidx3 := (cid_natSub.comp (hg.prod (cB12.comp hn))).mono (d' := 1) (e' := 1)
      have hbr3 := (cid_ite (cid_natLt.comp (ha.prod (ComputableInDegree.const 1)))
        (ComputableInDegree.natAdd.comp
          ((((cid_constMul (B₁ - 1)).comp cid_W).comp hn).prod hidx3))
        (ComputableInDegree.const 0)).mono (d' := 1) (e' := 1)
      have hidx4 := (cid_natSub.comp (hg.prod (cB121.comp hn))).mono (d' := 1) (e' := 1)
      have hbr4 := (cid_ite (cid_natLt.comp (ha.prod (ComputableInDegree.const 2)))
        (cid_ite (cid_natEq.comp (ha.prod (ComputableInDegree.const 0)))
          (ComputableInDegree.natAdd.comp ((cB12.comp hn).prod hidx4))
          (ComputableInDegree.natAdd.comp
            ((((cid_constMul (B₁ + B₂ - 1)).comp cid_W).comp hn).prod hidx4)))
        (ComputableInDegree.const 0)).mono (d' := 1) (e' := 1)
      have hfn := cid_ite (cid_natLt.comp (hg.prod (cB122.comp hn)))
        (cid_ite (cid_natLt.comp (hg.prod (cB1.comp hn))) hw₁
          (cid_ite (cid_natLt.comp (hg.prod (cB12.comp hn))) hbr2
            (cid_ite (cid_natLt.comp (hg.prod (cB121.comp hn))) hbr3 hbr4)))
        (ComputableInDegree.const 0)
      refine hfn.mono.of_enc_eq fun q => ?_
      rcases q with ⟨⟨g, a⟩, n⟩
      congr 1; dsimp only [Function.comp_apply]; rw [circGateWire_mkProgram]
      by_cases hgS : g < foBlocks (φ₁.imp φ₂) * foStride A n
      · have hgS' : g < (B₁ + B₂ + 2) * foStride A n := hgS
        rw [dite_eq_left hgS, ite_eq_left (decide_eq_true hgS')]
        have hLW : ∀ {l₁ l₂ : Line Unbounded.signature (0 * n) g}, l₁ = l₂ →
            (if ha : a < Unbounded.signature.Arity l₁.op then encodeWire (l₁.wires ⟨a, ha⟩)
              else 0) =
            (if ha : a < Unbounded.signature.Arity l₂.op then encodeWire (l₂.wires ⟨a, ha⟩)
              else 0) := by intro l₁ l₂ h; subst h; rfl
        by_cases h1 : g < B₁ * foStride A n
        · rw [ite_eq_left (decide_eq_true h1),
            hLW (show linesFO A (φ₁.imp φ₂) hA n ⟨g, hgS⟩ = linesFO A φ₁ hA₁ n ⟨g, h1⟩ by
              dsimp only [linesFO]; exact dite_eq_left h1),
            circGateWire_mkProgram, dite_eq_left h1]
        · rw [ite_eq_right (by simp [h1])]
          by_cases h2 : g < (B₁ + B₂) * foStride A n
          · rw [ite_eq_left (decide_eq_true h2)]
            have hr2 : g - B₁ * foStride A n < foBlocks φ₂ * foStride A n := by
              rw [add_mul] at h2; dsimp only [B₁, B₂] at h1 h2 ⊢; omega
            rw [hLW (show linesFO A (φ₁.imp φ₂) hA n ⟨g, hgS⟩ =
                (linesFO A φ₂ hA₂ n ⟨g - B₁ * foStride A n, hr2⟩).mapWires
                  (shiftGateWire (B₁ * foStride A n) (by dsimp only; omega)) by
                dsimp only [linesFO]; rw [dite_eq_right h1, dite_eq_left h2])]
            dsimp only [Function.comp_apply, Line.mapWires, Unbounded.signature]
            have har : circGateArity (fun n =>
                ⟨mkProgram (foBlocks φ₂ * foStride A n) (linesFO A φ₂ hA₂ n),
                  fun idx : Fin (foStride A n) =>
                    .gate ⟨(foBlocks φ₂ - 1) * foStride A n + idx.val,
                    by
                      have hp := foBlocks_pos φ₂
                      have hW : (foBlocks φ₂ - 1 + 1) * foStride A n =
                          foBlocks φ₂ * foStride A n := by rw [Nat.sub_add_cancel hp]
                      rw [Nat.succ_mul] at hW; omega⟩⟩) n (g - B₁ * foStride A n) =
                (linesFO A φ₂ hA₂ n ⟨g - B₁ * foStride A n, hr2⟩).op.arity := by
              rw [circGateArity_mkProgram, dite_eq_left hr2]
            by_cases hal : a < (linesFO A φ₂ hA₂ n ⟨g - B₁ * foStride A n, hr2⟩).op.arity
            · simp only [Unbounded.signature, hal, ↓reduceDIte,
                har, decide_true, ↓reduceIte, circGateWire_mkProgram, hr2]
              cases (linesFO A φ₂ hA₂ n ⟨g - B₁ * foStride A n, hr2⟩).wires ⟨a, hal⟩ with
              | input i => exact Fin.elim0 (Fin.cast (Nat.zero_mul n) i)
              | gate m => simp [shiftGateWire]
            · simp only [Unbounded.signature, hal, ↓reduceDIte,
                har, decide_false, Bool.false_eq_true, ↓reduceIte]
          · rw [ite_eq_right (by simp [h2])]
            by_cases h3 : g < (B₁ + B₂ + 1) * foStride A n
            · rw [ite_eq_left (decide_eq_true h3),
                hLW (show linesFO A (φ₁.imp φ₂) hA n ⟨g, hgS⟩ =
                  ⟨.not, fun _ => .gate ⟨(B₁ - 1) * foStride A n + (g - (B₁ + B₂) * foStride A n),
                    by
                      have hp := foBlocks_pos φ₁
                      have hW : (B₁ - 1 + 1) * foStride A n = B₁ * foStride A n := by
                        rw [Nat.sub_add_cancel hp]
                      rw [Nat.succ_mul] at hW
                      have h12 : (B₁ + B₂) * foStride A n = B₁ * foStride A n + B₂ * foStride A n :=
                        add_mul B₁ B₂ _
                      have h121 : (B₁ + B₂ + 1) * foStride A n =
                          (B₁ + B₂) * foStride A n + foStride A n := by ring
                      dsimp only; omega⟩⟩ by
                  dsimp only [linesFO]
                  rw [dite_eq_right h1, dite_eq_right h2, dite_eq_left h3])]
              by_cases ha1 : a < 1 <;> simp [ha1]
            · rw [ite_eq_right (by simp [h3]),
                hLW (show linesFO A (φ₁.imp φ₂) hA n ⟨g, hgS⟩ =
                  ⟨.or 2, fun a =>
                    if a.val = 0 then
                      .gate ⟨(B₁ + B₂) * foStride A n + (g - (B₁ + B₂ + 1) * foStride A n), by
                        have h121 : (B₁ + B₂ + 1) * foStride A n =
                            (B₁ + B₂) * foStride A n + foStride A n := by ring
                        have h122 : (B₁ + B₂ + 2) * foStride A n =
                            (B₁ + B₂ + 1) * foStride A n + foStride A n := by ring
                        dsimp only; omega⟩
                    else
                      .gate ⟨(B₁ + B₂ - 1) * foStride A n + (g - (B₁ + B₂ + 1) * foStride A n), by
                        have hp₂ := foBlocks_pos φ₂
                        have hW : (B₁ + B₂ - 1 + 1) * foStride A n = (B₁ + B₂) * foStride A n := by
                          rw [Nat.sub_add_cancel (by omega)]
                        rw [Nat.succ_mul] at hW
                        have h121 : (B₁ + B₂ + 1) * foStride A n =
                            (B₁ + B₂) * foStride A n + foStride A n := by ring
                        have h122 : (B₁ + B₂ + 2) * foStride A n =
                            (B₁ + B₂ + 1) * foStride A n + foStride A n := by ring
                        dsimp only; omega⟩⟩ by
                  dsimp only [linesFO]
                  rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3])]
              by_cases ha2 : a < 2
              · rw [dite_eq_left ha2, ite_eq_left (decide_eq_true ha2)]
                by_cases ha0 : a = 0 <;> simp [ha0]
              · simp [ha2]
      · have hgS' : ¬g < (B₁ + B₂ + 2) * foStride A n := hgS
        rw [dite_eq_right hgS, ite_eq_right (by simp [hgS'])]
  | @all k φ₁ ih₁ =>
    have hA₁ : r + (k + 1) + foQuantDepth φ₁ ≤ A := by simp only [foQuantDepth] at hA; omega
    obtain ⟨hk₁, ha₁, hw₁⟩ := ih₁ hA₁
    set B₁ := foBlocks φ₁
    have cB1 : ComputableInDegree (fun n => B₁ * foStride A n) encNat encNat 1 1 :=
      ((cid_constMul B₁).comp cid_W).mono
    have cB11 : ComputableInDegree (fun n => (B₁ + 1) * foStride A n) encNat encNat 1 1 :=
      ((cid_constMul (B₁ + 1)).comp cid_W).mono
    refine ⟨?_, ?_, ?_⟩
    · have hg : ComputableInDegree (fun q : ℕ × ℕ => q.1) (encPair encNat encNat) encNat 1 1 :=
        ComputableInDegree.fst encNat encNat
      have hn : ComputableInDegree (fun q : ℕ × ℕ => q.2) (encPair encNat encNat) encNat 1 1 :=
        ComputableInDegree.snd encNat encNat
      exact (cid_ite (cid_natLt.comp (hg.prod (cB11.comp hn)))
        (cid_ite (cid_natLt.comp (hg.prod (cB1.comp hn))) hk₁ (ComputableInDegree.const 1))
        (ComputableInDegree.const 0)).mono.of_enc_eq fun q => by
          rcases q with ⟨g, n⟩
          congr 1; dsimp only [Function.comp_apply]; rw [circGateKind_mkProgram]
          change (if h : g < (B₁ + 1) * foStride A n then _ else 0) = _
          by_cases hgS : g < (B₁ + 1) * foStride A n
          · rw [dite_eq_left hgS, ite_eq_left (decide_eq_true hgS)]; dsimp only [linesFO]
            by_cases h1 : g < B₁ * foStride A n
            · rw [dite_eq_left h1, ite_eq_left (decide_eq_true h1), circGateKind_mkProgram,
                dite_eq_left h1]
            · rw [dite_eq_right h1, ite_eq_right (by simp [h1])]; rfl
          · rw [dite_eq_right hgS, ite_eq_right (by simp [hgS])]
    · have hg : ComputableInDegree (fun q : ℕ × ℕ => q.1) (encPair encNat encNat) encNat 1 1 :=
        ComputableInDegree.fst encNat encNat
      have hn : ComputableInDegree (fun q : ℕ × ℕ => q.2) (encPair encNat encNat) encNat 1 1 :=
        ComputableInDegree.snd encNat encNat
      exact (cid_ite (cid_natLt.comp (hg.prod (cB11.comp hn)))
        (cid_ite (cid_natLt.comp (hg.prod (cB1.comp hn))) ha₁ (cid_dom.comp hn))
        (ComputableInDegree.const 0)).mono.of_enc_eq fun q => by
          rcases q with ⟨g, n⟩
          congr 1; dsimp only [Function.comp_apply]; rw [circGateArity_mkProgram]
          change (if h : g < (B₁ + 1) * foStride A n then _ else 0) = _
          by_cases hgS : g < (B₁ + 1) * foStride A n
          · rw [dite_eq_left hgS, ite_eq_left (decide_eq_true hgS)]; dsimp only [linesFO]
            by_cases h1 : g < B₁ * foStride A n
            · rw [dite_eq_left h1, ite_eq_left (decide_eq_true h1), circGateArity_mkProgram,
                dite_eq_left h1]
            · rw [dite_eq_right h1, ite_eq_right (by simp [h1])]
          · rw [dite_eq_right hgS, ite_eq_right (by simp [hgS])]
    · let enc2 := encPair encNat encNat
      let enc3 := encPair enc2 encNat
      have hg : ComputableInDegree (fun x : (ℕ × ℕ) × ℕ => x.1.1) enc3 encNat 1 1 :=
        ((ComputableInDegree.fst encNat encNat).comp (ComputableInDegree.fst enc2 encNat)).mono
      have ha : ComputableInDegree (fun x : (ℕ × ℕ) × ℕ => x.1.2) enc3 encNat 1 1 :=
        ((ComputableInDegree.snd encNat encNat).comp (ComputableInDegree.fst enc2 encNat)).mono
      have hn : ComputableInDegree (fun x : (ℕ × ℕ) × ℕ => x.2) enc3 encNat 1 1 :=
        ComputableInDegree.snd enc2 encNat
      have hidx := (cid_natSub.comp (hg.prod (cB1.comp hn))).mono (d' := 1) (e' := 1)
      have hset := cid_setSlot (r + k) ha hidx hn
      have hbr := (cid_ite (cid_natLt.comp (ha.prod (cid_dom.comp hn)))
        (ComputableInDegree.natAdd.comp
          ((((cid_constMul (B₁ - 1)).comp cid_W).comp hn).prod hset))
        (ComputableInDegree.const 0)).mono (d' := 1) (e' := 1)
      exact (cid_ite (cid_natLt.comp (hg.prod (cB11.comp hn)))
        (cid_ite (cid_natLt.comp (hg.prod (cB1.comp hn))) hw₁ hbr)
        (ComputableInDegree.const 0)).mono.of_enc_eq fun q => by
          rcases q with ⟨⟨g, a⟩, n⟩
          congr 1; dsimp only [Function.comp_apply]; rw [circGateWire_mkProgram]
          change (if h : g < (B₁ + 1) * foStride A n then _ else 0) = _
          by_cases hgS : g < (B₁ + 1) * foStride A n
          · rw [dite_eq_left hgS, ite_eq_left (decide_eq_true hgS)]
            have hLW : ∀ {l₁ l₂ : Line Unbounded.signature (0 * n) g}, l₁ = l₂ →
                (if ha : a < Unbounded.signature.Arity l₁.op then encodeWire (l₁.wires ⟨a, ha⟩)
                  else 0) =
                (if ha : a < Unbounded.signature.Arity l₂.op then encodeWire (l₂.wires ⟨a, ha⟩)
                  else 0) := by intro l₁ l₂ h; subst h; rfl
            by_cases h1 : g < B₁ * foStride A n
            · rw [ite_eq_left (decide_eq_true h1),
                hLW (show linesFO A φ₁.all hA n ⟨g, hgS⟩ = linesFO A φ₁ hA₁ n ⟨g, h1⟩ by
                  dsimp only [linesFO]; exact dite_eq_left h1),
                circGateWire_mkProgram, dite_eq_left h1]
            · rw [ite_eq_right (by simp [h1])]
              have hL : linesFO A φ₁.all hA n ⟨g, hgS⟩ =
                  ⟨.and (foDom n), fun a =>
                    .gate ⟨(B₁ - 1) * foStride A n +
                      setSlot (r + k) a.val (g - B₁ * foStride A n) n, by
                        have hp := foBlocks_pos φ₁
                        have hlt : g - B₁ * foStride A n < foStride A n := by
                          have hW : (B₁ + 1) * foStride A n = B₁ * foStride A n + foStride A n := by
                            ring
                          omega
                        have hset := setSlot_lt (by simp only [foQuantDepth] at hA; omega : r +
                          k < A)
                          a.isLt hlt
                        have hW : (B₁ - 1 + 1) * foStride A n = B₁ * foStride A n := by
                          rw [Nat.sub_add_cancel hp]
                        rw [Nat.succ_mul] at hW; dsimp only; omega⟩⟩ := by
                dsimp only [linesFO]; exact dite_eq_right h1
              rw [hLW hL]
              by_cases had : a < foDom n <;> simp [had]
          · rw [dite_eq_right hgS, ite_eq_right (by simp [hgS])]

end Papers.arxiv_2508_19392
