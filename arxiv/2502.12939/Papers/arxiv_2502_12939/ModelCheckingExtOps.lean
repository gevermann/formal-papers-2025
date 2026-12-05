module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timon Barlag, Nicolas Fröhlich, Teemu
   Hankala, Miika Hannula, Minna Hirvonen, Vivian Holzapfel, Juha Kontinen, Arne Meier, Laura
   Strieker, "Logic and Computation through the Lens of Semirings", arXiv:2502.12939v1,
   https://arxiv.org/abs/2502.12939v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_12939.FoldedKTM
public import Papers.arxiv_2502_12939.BSSToKTM
public import Papers.arxiv_2502_12939.KTuringSim
public import Papers.arxiv_2502_12939.SemiringFOExt
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-Space Built-In Relations and `KTMProg` Primitives (`ModelCheckingExtOps`)

Defines `encodeArbInput`, `ArbFamily.BSSPolySpaceComputable`, `PolySpaceArb`, and
`ArbFamily.KTMPolySpaceComputable` (with equivalence via `BSSToKTM` and `KTuringSim`), together with
the `ExtSym`/`ExtReg`/`ExtTape` primitives used by `ModelCheckingExt` (`main.tex:1245-1248`).
-/

public section

namespace Papers.arxiv_2502_12939

universe u

/-! ### Part 1: Unary Input Encoding and `PolySpaceArb K bo` -/

section PolySpaceArbDefs

/-- Semiring-uniform `{0, 1}` unary encoding of domain size `m` and tuple `a : Fin k → Fin m` in
`K^*`: `1^m, 0, 1^{a 0}, 0, ..., 1^{a (k - 1)}, 0`. Works over every nontrivial semiring `K`. -/
@[expose] def encodeArbInput (K : Type u) [Semiring K] (m : ℕ) {k : ℕ} (a : Fin k → Fin m) :
    List K :=
  List.replicate m (1 : K) ++ (0 : K) ::
    ((List.finRange k).flatMap fun i => List.replicate (a i).val (1 : K) ++ [0])

theorem encodeArbInput_eq (K : Type u) [Semiring K] (m : ℕ) {k : ℕ} (a : Fin k → Fin m) :
    encodeArbInput K m a =
      List.replicate m (1 : K) ++ (0 : K) ::
        ((List.finRange k).flatMap fun i => List.replicate (a i).val (1 : K) ++ [0]) := rfl

theorem encodeArbInput_length_le (K : Type u) [Semiring K] (m : ℕ) {k : ℕ} (a : Fin k → Fin m) :
    (encodeArbInput K m a).length ≤ (k + 1) * (m + 1) := by
  have hflat : ∀ (l : List (Fin k)),
      (l.flatMap fun i => List.replicate (a i).val (1 : K) ++ [0]).length ≤ l.length * (m + 1) := by
    intro l
    induction l with
    | nil => simp
    | cons i tl ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_replicate, List.length_cons,
        List.length_nil]
      have hi : (a i).val < m := (a i).isLt
      have hmul : (tl.length + 1) * (m + 1) = m + 1 + tl.length * (m + 1) := by ring
      omega
  have h1 := hflat (List.finRange k)
  simp only [List.length_finRange] at h1
  simp only [encodeArbInput, List.length_append, List.length_replicate, List.length_cons]
  have hmul : (k + 1) * (m + 1) = (m + 1) + k * (m + 1) := by ring
  omega

/-- A built-in family `f : ArbFamily K` is computable in polynomial space on a `BSS_K` machine if
some `BSSMachine K bo` computes `[f.eval m a]` on `encodeArbInput K m a` in space `≤ s m` for a
polynomially bounded `s : ℕ → ℕ`. -/
@[expose] def ArbFamily.BSSPolySpaceComputable {K : Type u} [Semiring K] [Nontrivial K]
    (bo : BranchOrder K) (f : ArbFamily K) : Prop :=
  ∃ (M : BSSMachine K bo) (s : ℕ → ℕ), Cslib.PolynomiallyBounded s ∧
    ∀ (m : ℕ) (a : Fin f.arity → Fin m),
      ∃ t : ℕ, M.HaltsWith (encodeArbInput K m a) [f.eval m a] t ∧
        M.spaceUsed (encodeArbInput K m a) t ≤ s m

/-- The family `PolySpaceArb K bo ⊆ Arb_K` of all built-in functions computable in polynomial space
on a `BSS_K` machine. -/
@[expose] def PolySpaceArb (K : Type u) [Semiring K] [Nontrivial K] (bo : BranchOrder K) :
    Set (ArbFamily K) :=
  { f | f.BSSPolySpaceComputable bo }

/-- Equivalent `K`-Turing machine characterization of polynomial-space built-in families. -/
@[expose] def ArbFamily.KTMPolySpaceComputable {K : Type u} [Semiring K]
    (bo : BranchOrder K) (f : ArbFamily K) : Prop :=
  ∃ (M : KTuringMachine K bo) (s : ℕ → ℕ), Cslib.PolynomiallyBounded s ∧
    ∀ (m : ℕ) (a : Fin f.arity → Fin m),
      ∃ t : ℕ, M.HaltsWith (encodeArbInput K m a) [f.eval m a] t ∧
        M.spaceUsed (encodeArbInput K m a) t ≤ s m

theorem ArbFamily.bssPolySpaceComputable_iff_ktmPolySpaceComputable {K : Type u} [Semiring K]
    [Nontrivial K] (bo : BranchOrder K) (f : ArbFamily K) :
    f.BSSPolySpaceComputable bo ↔ f.KTMPolySpaceComputable bo := by
  constructor
  · rintro ⟨M, s, hs, hcomp⟩
    obtain ⟨M', c, hsim⟩ := exists_ktm_simulating_bss_one M
    refine ⟨M', fun m => c * s m + c,
      ((by fun_prop : Cslib.PolynomiallyBounded (fun _ => c)).mul hs).add (by fun_prop),
      fun m a => ?_⟩
    obtain ⟨t, hh, hsp⟩ := hcomp m a
    obtain ⟨t', hh', hsp'⟩ := hsim (encodeArbInput K m a) (f.eval m a) t hh
    exact ⟨t', hh', hsp'.trans (Nat.add_le_add_right (Nat.mul_le_mul_left c hsp) c)⟩
  · rintro ⟨M, s, hs, hcomp⟩
    obtain ⟨M', c, hsim⟩ := exists_bss_simulating_ktm M
    refine ⟨M', fun m => c * s m + c,
      ((by fun_prop : Cslib.PolynomiallyBounded (fun _ => c)).mul hs).add (by fun_prop),
      fun m a => ?_⟩
    obtain ⟨t, hh, hsp⟩ := hcomp m a
    obtain ⟨t', _, hh', hsp'⟩ := hsim (encodeArbInput K m a) [f.eval m a] t hh
    exact ⟨t', hh', hsp'.trans (Nat.add_le_add_right (Nat.mul_le_mul_left c hsp) c)⟩

theorem empty_subset_polySpaceArb (K : Type u) [Semiring K] [Nontrivial K] (bo : BranchOrder K) :
    (∅ : Set (ArbFamily K)) ⊆ PolySpaceArb K bo :=
  Set.empty_subset _

end PolySpaceArbDefs

/-! ### Part 2: Fixed-Sentence Alphabet `ExtSym`, Registers `ExtReg`, and `ExtTape` -/

section ExtSymAndReg

/-- Tape alphabet for fixed-sentence `FO(O, PolySpaceArb)` evaluation with built-in `K`-TMs
`subM : Fin σ.numRels × Bool → KTuringMachine K bo`. -/
inductive ExtSym (σ : RelVocab) {K : Type u} [Semiring K] {bo : BranchOrder K}
    (subM : Fin σ.numRels × Bool → KTuringMachine K bo) : Type
  | blank
  | cell0
  | inputEnd
  | uOne
  | uMark
  | uMark2
  | sep
  | workEnd
  | subSym (p : Fin σ.numRels × Bool) (g : FoldSym (subM p).Γ)

/-- Register set for fixed-sentence `FO(O, PolySpaceArb)` evaluation: `0` is default, `1` is
`rSave`, `2 .. D + 1` hold nested subformula values, and `.inr ⟨p, r⟩` embeds the registers of
built-in subroutine `subM p`. -/
abbrev ExtReg (σ : RelVocab) {K : Type u} [Semiring K] {bo : BranchOrder K}
    (subM : Fin σ.numRels × Bool → KTuringMachine K bo) (D : ℕ) : Type :=
  Fin (D + 2) ⊕ (p : Fin σ.numRels × Bool) × Option (subM p).R

end ExtSymAndReg

section ExtTapePrimitives

variable {K : Type u} [CommSemiring K] {bo : BranchOrder K}

/-- Encode `ExtSym` into a finite sum + sigma type. -/
def extSymToSum {σ : RelVocab} {subM : Fin σ.numRels × Bool → KTuringMachine K bo} :
    ExtSym σ subM → Fin 8 ⊕ (p : Fin σ.numRels × Bool) × FoldSym (subM p).Γ
  | .blank => .inl 0
  | .cell0 => .inl 1
  | .inputEnd => .inl 2
  | .uOne => .inl 3
  | .uMark => .inl 4
  | .uMark2 => .inl 5
  | .sep => .inl 6
  | .workEnd => .inl 7
  | .subSym p g => .inr ⟨p, g⟩

/-- Decode a finite sum + sigma value back into `ExtSym`. -/
def sumToExtSym {σ : RelVocab} {subM : Fin σ.numRels × Bool → KTuringMachine K bo} :
    Fin 8 ⊕ (p : Fin σ.numRels × Bool) × FoldSym (subM p).Γ → ExtSym σ subM
  | .inl ⟨0, _⟩ => .blank
  | .inl ⟨1, _⟩ => .cell0
  | .inl ⟨2, _⟩ => .inputEnd
  | .inl ⟨3, _⟩ => .uOne
  | .inl ⟨4, _⟩ => .uMark
  | .inl ⟨5, _⟩ => .uMark2
  | .inl ⟨6, _⟩ => .sep
  | .inl ⟨_, _⟩ => .workEnd
  | .inr ⟨p, g⟩ => .subSym p g

/-- Equivalence between `ExtSym σ subM` and its finite sum + sigma encoding. -/
def extSymEquiv {σ : RelVocab} (subM : Fin σ.numRels × Bool → KTuringMachine K bo) :
    (Fin 8 ⊕ (p : Fin σ.numRels × Bool) × FoldSym (subM p).Γ) ≃ ExtSym σ subM where
  toFun := sumToExtSym
  invFun := extSymToSum
  left_inv := fun x => by
    rcases x with i | ⟨p, g⟩
    · fin_cases i <;> rfl
    · rfl
  right_inv := fun s => by cases s <;> rfl

instance ExtSym.instFintype {σ : RelVocab} (subM : Fin σ.numRels × Bool → KTuringMachine K bo) :
    Fintype (ExtSym σ subM) :=
  let _ : ∀ p : Fin σ.numRels × Bool, Fintype (FoldSym (subM p).Γ) :=
    fun p => @FoldSym.instFintype _ (subM p).fintypeΓ
  Fintype.ofEquiv _ (extSymEquiv subM)

instance ExtSym.instDecidableEq {σ : RelVocab} (subM : Fin σ.numRels × Bool → KTuringMachine K bo) :
    DecidableEq (ExtSym σ subM) :=
  let _ : ∀ p : Fin σ.numRels × Bool, DecidableEq (FoldSym (subM p).Γ) :=
    fun p => @instDecidableEqFoldSym _ (subM p).decEqΓ
  @Equiv.decidableEq _ _ (extSymEquiv subM).symm inferInstance

instance ExtReg.instFintype {σ : RelVocab} (subM : Fin σ.numRels × Bool → KTuringMachine K bo)
    (D : ℕ) : Fintype (ExtReg σ subM D) :=
  let _ : ∀ p : Fin σ.numRels × Bool, Fintype (Option (subM p).R) :=
    fun p => @instFintypeOption _ (subM p).fintypeR
  inferInstance

instance ExtReg.instDecidableEq {σ : RelVocab} (subM : Fin σ.numRels × Bool → KTuringMachine K bo)
    (D : ℕ) : DecidableEq (ExtReg σ subM D) :=
  let _ : ∀ p : Fin σ.numRels × Bool, DecidableEq (Option (subM p).R) :=
    fun p => @Option.instDecidableEq _ (subM p).decEqR
  inferInstance

/-- Shorthand for `KTMProg` over `ExtSym σ subM` and `ExtReg σ subM D`. -/
abbrev ExtProg (σ : RelVocab)
    (subM : Fin σ.numRels × Bool → KTuringMachine K bo) (D : ℕ) : Type (max 1 u) :=
  KTMProg K bo (ExtSym σ subM) .blank (ExtReg σ subM D)

variable {σ : RelVocab} {subM : Fin σ.numRels × Bool → KTuringMachine K bo} {D : ℕ}

/-- Default register `.inl 0`. -/
@[expose] def rDef : ExtReg σ subM D := .inl 0

/-- Cursor-save register `.inl 1`. -/
@[expose] def rSave : ExtReg σ subM D := .inl 1

/-- Value register `.inl ⟨k + 2, _⟩` for `k < D`. -/
@[expose] def rVal (k : ℕ) (hk : k < D) : ExtReg σ subM D := .inl ⟨k + 2, by omega⟩

/-- Cell predicate testing equality with `.inl s`. -/
@[expose] def extIsSym (s : ExtSym σ subM) : ExtSym σ subM ⊕ Unit → Bool
  | .inl g => decide (g = s)
  | .inr () => false

@[simp] theorem extIsSym_inl_eq_true (s g : ExtSym σ subM) :
    extIsSym s (.inl g) = true ↔ g = s := by simp [extIsSym]
@[simp] theorem extIsSym_inl_eq_false (s g : ExtSym σ subM) :
    extIsSym s (.inl g) = false ↔ g ≠ s := by simp [extIsSym]
@[simp] theorem extIsSym_inr (s : ExtSym σ subM) : extIsSym s (.inr ()) = false := rfl
theorem extIsSym_inl_decide (s g : ExtSym σ subM) : extIsSym s (.inl g) = decide (g = s) := rfl

/-- Cell predicate testing whether a cell is a `K` value. -/
@[expose] def extIsK : ExtSym σ subM ⊕ Unit → Bool
  | .inl _ => false
  | .inr () => true

/-- Cell predicate testing whether a cell is NOT `.inl s`. -/
@[expose] def extNotSym (s : ExtSym σ subM) : ExtSym σ subM ⊕ Unit → Bool
  | .inl g => !decide (g = s)
  | .inr () => true

@[simp] theorem extNotSym_inl_eq_false (s g : ExtSym σ subM) :
    extNotSym s (.inl g) = false ↔ g = s := by simp [extNotSym]
@[simp] theorem extNotSym_inl_eq_true (s g : ExtSym σ subM) :
    extNotSym s (.inl g) = true ↔ g ≠ s := by simp [extNotSym]
@[simp] theorem extNotSym_inr (s : ExtSym σ subM) : extNotSym s (.inr ()) = true := rfl
theorem extNotSym_inl_decide (s g : ExtSym σ subM) : extNotSym s (.inl g) = !decide (g = s) := rfl

/-- Unary slot list `[1^m, sep, 1^{v_1}, ..., sep, 1^{v_d}]`. -/
@[expose] def slotsList (m : ℕ) (vals : List ℕ) : List (ExtSym σ subM) :=
  List.replicate m .uOne ++ (vals.flatMap fun v => .sep :: List.replicate v .uOne)

theorem slotsList_eq (m : ℕ) (vals : List ℕ) :
    slotsList (σ := σ) (subM := subM) m vals =
      List.replicate m .uOne ++ (vals.flatMap fun v => .sep :: List.replicate v .uOne) := rfl

theorem slotsList_nil (m : ℕ) :
    slotsList (σ := σ) (subM := subM) m [] = List.replicate m .uOne := by
  simp [slotsList]

theorem slotsList_append_singleton (m : ℕ) (vals : List ℕ) (v : ℕ) :
    slotsList (σ := σ) (subM := subM) m (vals ++ [v]) =
      slotsList m vals ++ (.sep :: List.replicate v .uOne) := by
  simp [slotsList, List.append_assoc]

theorem slotsList_length_le (m : ℕ) (vals : List ℕ) (hvals : ∀ v ∈ vals, v ≤ m) :
    (slotsList (σ := σ) (subM := subM) m vals).length ≤ (vals.length + 1) * (m + 1) := by
  have hflat : ∀ (l : List ℕ), (∀ v ∈ l, v ≤ m) →
      (l.flatMap fun v => (ExtSym.sep (σ := σ) (subM := subM)) :: List.replicate v .uOne).length ≤
        l.length * (m + 1) := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons v tl ih =>
      intro hv
      simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_replicate]
      have h1 := hv v List.mem_cons_self
      have h2 := ih fun w hw => hv w (List.mem_cons_of_mem v hw)
      have hmul : (tl.length + 1) * (m + 1) = (m + 1) + tl.length * (m + 1) := by ring
      omega
  have h := hflat vals hvals
  simp only [slotsList, List.length_append, List.length_replicate]
  have hmul : (vals.length + 1) * (m + 1) = (m + 1) + vals.length * (m + 1) := by ring
  omega

theorem slotsList_mem_only (m : ℕ) (vals : List ℕ) {g : ExtSym σ subM}
    (hg : g ∈ slotsList m vals) : g = .uOne ∨ g = .sep := by
  simp only [slotsList, List.mem_append, List.mem_replicate, List.mem_flatMap,
    List.mem_cons] at hg
  rcases hg with ⟨_, rfl⟩ | ⟨_, _, rfl | ⟨_, rfl⟩⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- Coordinate of `.workEnd` for input `xs`, domain size `m`, and active unary slots `vals`. -/
@[expose] def extWEnd (xs : List K) (m : ℕ) (vals : List ℕ) : ℤ :=
  (xs.length : ℤ) + 2 + ((slotsList (σ := σ) (subM := subM) m vals).length : ℤ)

theorem extWEnd_eq (xs : List K) (m : ℕ) (vals : List ℕ) :
    extWEnd (σ := σ) (subM := subM) xs m vals =
      (xs.length : ℤ) + 2 + ((slotsList (σ := σ) (subM := subM) m vals).length : ℤ) := rfl

/-- Canonical tape invariant `ExtTape xs m vals T` with intact `xs` at `1..N`, `.cell0` at `-1`,
`.blank` at `0` and `< -1`, `.inputEnd` at `N + 1`, `slotsList m vals` in `[N + 2 .. wEnd - 1]`,
`.workEnd` at `wEnd`, and `.blank` at every `i > wEnd`. -/
structure ExtTape (xs : List K) (m : ℕ) (vals : List ℕ) (T : ℤ → ExtSym σ subM ⊕ K) : Prop where
  hN : 1 ≤ xs.length
  hm : 1 ≤ m
  hlt_neg1 : ∀ i : ℤ, i < -1 → T i = .inl .blank
  hat_neg1 : T (-1) = .inl .cell0
  hat_zero : T 0 = .inl .blank
  hxs : ∀ k : ℕ, (hk : k < xs.length) → T (1 + (k : ℤ)) = .inr (xs[k]'hk)
  hat_inEnd : T ((xs.length : ℤ) + 1) = .inl .inputEnd
  hslots : ∀ k : ℕ, (hk : k < (slotsList (σ := σ) (subM := subM) m vals).length) →
    T ((xs.length : ℤ) + 2 + (k : ℤ)) = .inl ((slotsList m vals)[k]'hk)
  hat_wEnd : T (extWEnd (σ := σ) (subM := subM) xs m vals) = .inl .workEnd
  hgt_wEnd : ∀ i : ℤ, extWEnd (σ := σ) (subM := subM) xs m vals < i → T i = .inl .blank

namespace ExtTape

variable {xs : List K} {m : ℕ} {vals : List ℕ} {T : ℤ → ExtSym σ subM ⊕ K}

theorem wEnd_gt_inEnd (hT : ExtTape (σ := σ) (subM := subM) xs m vals T) :
    (xs.length : ℤ) + 2 < extWEnd (σ := σ) (subM := subM) xs m vals := by
  have hm := hT.hm
  dsimp only [extWEnd, slotsList]
  simp only [List.length_append, List.length_replicate]
  omega

theorem ne_cell0_of_ge_zero (hT : ExtTape (σ := σ) (subM := subM) xs m vals T) {i : ℤ}
    (hi : 0 ≤ i) : T i ≠ .inl .cell0 := by
  by_cases h0 : i = 0
  · subst h0; rw [hT.hat_zero]; simp
  · by_cases h1 : i ≤ (xs.length : ℤ)
    · set k := (i - 1).toNat
      rw [show i = 1 + (k : ℤ) by omega, hT.hxs k (by omega)]; simp
    · by_cases h2 : i = (xs.length : ℤ) + 1
      · subst h2; rw [hT.hat_inEnd]; simp
      · by_cases h3 : i < extWEnd (σ := σ) (subM := subM) xs m vals
        · set k := (i - ((xs.length : ℤ) + 2)).toNat
          have hk : k < (slotsList (σ := σ) (subM := subM) m vals).length := by
            dsimp only [extWEnd] at h3; omega
          rw [show i = (xs.length : ℤ) + 2 + (k : ℤ) by omega, hT.hslots k hk]
          rcases slotsList_mem_only m vals (List.getElem_mem hk) with h | h <;> (rw [h]; simp)
        · by_cases h4 : i = extWEnd (σ := σ) (subM := subM) xs m vals
          · subst h4; rw [hT.hat_wEnd]; simp
          · rw [hT.hgt_wEnd i (by omega)]; simp

theorem ne_workEnd_of_lt (hT : ExtTape (σ := σ) (subM := subM) xs m vals T) {i : ℤ}
    (hi : i < extWEnd (σ := σ) (subM := subM) xs m vals) : T i ≠ .inl .workEnd := by
  by_cases hlt : i < -1
  · rw [hT.hlt_neg1 i hlt]; simp
  · by_cases hm1 : i = -1
    · subst hm1; rw [hT.hat_neg1]; simp
    · by_cases h0 : i = 0
      · subst h0; rw [hT.hat_zero]; simp
      · by_cases h1 : i ≤ (xs.length : ℤ)
        · set k := (i - 1).toNat
          rw [show i = 1 + (k : ℤ) by omega, hT.hxs k (by omega)]; simp
        · by_cases h2 : i = (xs.length : ℤ) + 1
          · subst h2; rw [hT.hat_inEnd]; simp
          · set k := (i - ((xs.length : ℤ) + 2)).toNat
            have hk : k < (slotsList (σ := σ) (subM := subM) m vals).length := by
              dsimp only [extWEnd] at hi; omega
            rw [show i = (xs.length : ℤ) + 2 + (k : ℤ) by omega, hT.hslots k hk]
            rcases slotsList_mem_only m vals (List.getElem_mem hk) with h | h <;> (rw [h]; simp)

theorem ne_inputEnd_of_gt (hT : ExtTape (σ := σ) (subM := subM) xs m vals T) {i : ℤ}
    (hi : (xs.length : ℤ) + 1 < i) : T i ≠ .inl .inputEnd := by
  by_cases h3 : i < extWEnd (σ := σ) (subM := subM) xs m vals
  · set k := (i - ((xs.length : ℤ) + 2)).toNat
    have hk : k < (slotsList (σ := σ) (subM := subM) m vals).length := by
      dsimp only [extWEnd] at h3; omega
    rw [show i = (xs.length : ℤ) + 2 + (k : ℤ) by omega, hT.hslots k hk]
    rcases slotsList_mem_only m vals (List.getElem_mem hk) with h | h <;> (rw [h]; simp)
  · by_cases h4 : i = extWEnd (σ := σ) (subM := subM) xs m vals
    · subst h4; rw [hT.hat_wEnd]; simp
    · rw [hT.hgt_wEnd i (by omega)]; simp

private theorem ne_sym_all (hT : ExtTape (σ := σ) (subM := subM) xs m vals T) (s : ExtSym σ subM)
    (hs1 : s ≠ .blank) (hs2 : s ≠ .cell0) (hs3 : s ≠ .inputEnd) (hs4 : s ≠ .uOne)
    (hs5 : s ≠ .sep) (hs6 : s ≠ .workEnd) (i : ℤ) : T i ≠ .inl s := by
  by_cases hlt : i < -1
  · rw [hT.hlt_neg1 i hlt]; simp [hs1.symm]
  · by_cases hm1 : i = -1
    · subst hm1; rw [hT.hat_neg1]; simp [hs2.symm]
    · by_cases h0 : i = 0
      · subst h0; rw [hT.hat_zero]; simp [hs1.symm]
      · by_cases h1 : i ≤ (xs.length : ℤ)
        · set k := (i - 1).toNat
          rw [show i = 1 + (k : ℤ) by omega, hT.hxs k (by omega)]; simp
        · by_cases h2 : i = (xs.length : ℤ) + 1
          · subst h2; rw [hT.hat_inEnd]; simp [hs3.symm]
          · by_cases h3 : i < extWEnd (σ := σ) (subM := subM) xs m vals
            · set k := (i - ((xs.length : ℤ) + 2)).toNat
              have hk : k < (slotsList (σ := σ) (subM := subM) m vals).length := by
                dsimp only [extWEnd] at h3; omega
              rw [show i = (xs.length : ℤ) + 2 + (k : ℤ) by omega, hT.hslots k hk]
              rcases slotsList_mem_only m vals (List.getElem_mem hk) with h | h <;>
                (rw [h]; simp [hs4.symm, hs5.symm])
            · by_cases h4 : i = extWEnd (σ := σ) (subM := subM) xs m vals
              · subst h4; rw [hT.hat_wEnd]; simp [hs6.symm]
              · rw [hT.hgt_wEnd i (by omega)]; simp [hs1.symm]

theorem ne_uMark (hT : ExtTape (σ := σ) (subM := subM) xs m vals T) (i : ℤ) :
    T i ≠ .inl .uMark :=
  hT.ne_sym_all .uMark (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) i

theorem ne_uMark2 (hT : ExtTape (σ := σ) (subM := subM) xs m vals T) (i : ℤ) :
    T i ≠ .inl .uMark2 :=
  hT.ne_sym_all .uMark2 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) i

theorem ne_blank_of_pos_le_wEnd (hT : ExtTape (σ := σ) (subM := subM) xs m vals T) {i : ℤ}
    (hi1 : 1 ≤ i) (hi2 : i ≤ extWEnd (σ := σ) (subM := subM) xs m vals) : T i ≠ .inl .blank := by
  by_cases h1 : i ≤ (xs.length : ℤ)
  · set k := (i - 1).toNat
    rw [show i = 1 + (k : ℤ) by omega, hT.hxs k (by omega)]; simp
  · by_cases h2 : i = (xs.length : ℤ) + 1
    · subst h2; rw [hT.hat_inEnd]; simp
    · by_cases h3 : i < extWEnd (σ := σ) (subM := subM) xs m vals
      · set k := (i - ((xs.length : ℤ) + 2)).toNat
        have hk : k < (slotsList (σ := σ) (subM := subM) m vals).length := by
          dsimp only [extWEnd] at h3; omega
        rw [show i = (xs.length : ℤ) + 2 + (k : ℤ) by omega, hT.hslots k hk]
        rcases slotsList_mem_only m vals (List.getElem_mem hk) with h | h <;> (rw [h]; simp)
      · have h4 : i = extWEnd (σ := σ) (subM := subM) xs m vals := by omega
        subst h4; rw [hT.hat_wEnd]; simp

end ExtTape

/-! ### Part 3: Register Arithmetic & Comparison Subroutines (Head at `wEnd`) -/

theorem scanL_cell0_runs {xs : List K} {m : ℕ} {vals : List ℕ}
    {T : ℤ → ExtSym σ subM ⊕ K} (hT : ExtTape xs m vals T) (regs : ExtReg σ subM D → K)
    {h : ℤ} (hh0 : 0 ≤ h) (_hhW : h ≤ extWEnd (σ := σ) (subM := subM) xs m vals) :
    (KTMProg.scanLeft (K := K) (bo := bo) (blank := ExtSym.blank) (rDef (σ := σ) (subM := subM)
      (D := D)) (extIsSym .cell0)).Runs regs T h regs T (-1) (-1) h ((h + 1).toNat + 1) := by
  have hsc := KTMProg.runs_scanLeft (K := K) (bo := bo) (blank := ExtSym.blank)
    (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .cell0) regs T h (h + 1).toNat
    (fun k hk => by
      have hne := hT.ne_cell0_of_ge_zero (i := h - (k : ℤ)) (by omega)
      rcases hc : T (h - (k : ℤ)) with g | a
      · simp only [extIsSym, decide_eq_false_iff_not]; intro he; exact hne (by rw [hc, he])
      · rfl)
    (by rw [show h - ((h + 1).toNat : ℤ) = -1 by omega, hT.hat_neg1]; simp [extIsSym])
  rwa [show h - ((h + 1).toNat : ℤ) = -1 by omega] at hsc

theorem scanR_wEnd_runs {xs : List K} {m : ℕ} {vals : List ℕ}
    {T : ℤ → ExtSym σ subM ⊕ K} (hT : ExtTape xs m vals T) (regs : ExtReg σ subM D → K)
    {h : ℤ} (hhW : h ≤ extWEnd (σ := σ) (subM := subM) xs m vals) :
    let wEnd := extWEnd (σ := σ) (subM := subM) xs m vals
    (KTMProg.scanRight (K := K) (bo := bo) (blank := ExtSym.blank) (rDef (σ := σ) (subM := subM)
      (D := D)) (extIsSym .workEnd)).Runs regs T h regs T wEnd h wEnd
      ((wEnd - h).toNat + 1) := by
  dsimp only
  set wEnd := extWEnd (σ := σ) (subM := subM) xs m vals
  have hsc := KTMProg.runs_scanRight (K := K) (bo := bo) (blank := ExtSym.blank)
    (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .workEnd) regs T h (wEnd - h).toNat
    (fun k hk => by
      have hne := hT.ne_workEnd_of_lt (i := h + (k : ℤ)) (by omega)
      rcases hc : T (h + (k : ℤ)) with g | a
      · simp only [extIsSym, decide_eq_false_iff_not]; intro he; exact hne (by rw [hc, he])
      · rfl)
    (by rw [show h + ((wEnd - h).toNat : ℤ) = wEnd by omega, hT.hat_wEnd]; simp [extIsSym])
  rwa [show h + ((wEnd - h).toNat : ℤ) = wEnd by omega] at hsc

/-- Execute a `K`-register operation at coordinate `0` (starting from `wEnd` and returning to
`wEnd`, erasing cell `0` back to `.blank`). -/
def runAtZero (op : ExtProg σ subM D) : ExtProg σ subM D :=
  (KTMProg.scanLeft rDef (extIsSym .cell0)).seq <|
  (KTMProg.move rDef .left).seq <|
  op.seq <|
  (KTMProg.writeSym rDef .blank .left).seq <|
  KTMProg.scanRight rDef (extIsSym .workEnd)

private theorem runs_runAtZero {xs : List K} {m : ℕ} {vals : List ℕ}
    {T : ℤ → ExtSym σ subM ⊕ K} (hT : ExtTape xs m vals T)
    (op : ExtProg σ subM D) {regs regs' : ExtReg σ subM D → K} {c : ExtSym σ subM ⊕ K} {tOp : ℕ}
    (hop : op.Runs regs T 0 regs' (Function.update T 0 c) 0 0 0 tOp) :
    let wEnd := extWEnd (σ := σ) (subM := subM) xs m vals
    ∃ t : ℕ, (runAtZero op).Runs regs T wEnd regs' T wEnd (-1) wEnd t := by
  dsimp only
  set wEnd := extWEnd (σ := σ) (subM := subM) xs m vals
  have hwPos : 1 ≤ wEnd := by have := hT.wEnd_gt_inEnd; omega
  have h1 := scanL_cell0_runs (D := D) hT regs (h := wEnd) (by omega) (le_refl _)
  have h2 := (KTMProg.runs_move (K := K) (bo := bo) (Γ := ExtSym σ subM) (blank := .blank)
    (rDef (σ := σ) (subM := subM) (D := D)) .left regs T (-1)).mono_band
    (lo' := -1) (hi' := wEnd) (by simp) (by simp; omega)
  simp only [KTMShift.delta_left, show (-1 : ℤ) + 1 = 0 by omega] at h2
  have h3 := hop.mono_band (lo' := -1) (hi' := wEnd) (by omega) (by omega)
  have hRest0 : Function.update (Function.update T 0 c) 0 (.inl .blank) = T := by
    funext i; by_cases hi : i = 0
    · subst hi; simp [hT.hat_zero]
    · simp [Function.update_of_ne hi]
  have h4 := (KTMProg.runs_writeSym (K := K) (bo := bo) (Γ := ExtSym σ subM) (blank := .blank)
    (rDef (σ := σ) (subM := subM) (D := D)) .blank .left regs' (Function.update T 0 c) 0).mono_band
    (lo' := -1) (hi' := wEnd) (by simp) (by simp; omega)
  simp only [KTMShift.delta_left, zero_add, hRest0] at h4
  have h5 := (scanR_wEnd_runs (D := D) hT regs' (h := 1) (by omega)).mono_band
    (lo' := -1) (hi' := wEnd) (by omega) (le_refl _)
  exact ⟨_, h1.seq (h2.seq (h3.seq (h4.seq h5)))⟩

/-- Store constant `c : K` into register `r`. -/
def extWriteRegConst (r : ExtReg σ subM D) (c : K) : ExtProg σ subM D :=
  runAtZero ((KTMProg.writeConst rDef c .stay).seq (KTMProg.loadReg r .stay))

theorem runs_extWriteRegConst {xs : List K} {m : ℕ} {vals : List ℕ}
    {T : ℤ → ExtSym σ subM ⊕ K} (hT : ExtTape xs m vals T)
    (regs : ExtReg σ subM D → K) (r : ExtReg σ subM D) (c : K) :
    let wEnd := extWEnd (σ := σ) (subM := subM) xs m vals
    ∃ t : ℕ, (extWriteRegConst r c).Runs regs T wEnd
      (Function.update regs r c) T wEnd (-1) wEnd t := by
  have h1 := KTMProg.runs_writeConst (K := K) (bo := bo) (Γ := ExtSym σ subM) (blank := .blank)
    (rDef (σ := σ) (subM := subM) (D := D)) c .stay regs T 0
  simp only [KTMShift.delta_stay, add_zero, min_self, max_self] at h1
  have h2 := KTMProg.runs_loadReg (K := K) (bo := bo) (Γ := ExtSym σ subM) (blank := .blank)
    r .stay regs (Function.update T 0 (.inr c)) 0 (Function.update_self _ _ _)
  simp only [KTMShift.delta_stay, add_zero, min_self, max_self] at h2
  exact runs_runAtZero hT _ (h1.seq h2)

/-- Copy register `rSrc` into register `rDst`. -/
def extCopyReg (rSrc rDst : ExtReg σ subM D) : ExtProg σ subM D :=
  runAtZero ((KTMProg.restoreFromReg rDef rSrc .stay).seq (KTMProg.loadReg rDst .stay))

theorem runs_extCopyReg {xs : List K} {m : ℕ} {vals : List ℕ}
    {T : ℤ → ExtSym σ subM ⊕ K} (hT : ExtTape xs m vals T)
    (regs : ExtReg σ subM D → K) (rSrc rDst : ExtReg σ subM D) :
    let wEnd := extWEnd (σ := σ) (subM := subM) xs m vals
    ∃ t : ℕ, (extCopyReg rSrc rDst).Runs regs T wEnd
      (Function.update regs rDst (regs rSrc)) T wEnd (-1) wEnd t := by
  have h1 := KTMProg.runs_restoreFromReg (K := K) (bo := bo) (Γ := ExtSym σ subM) (blank := .blank)
    (rDef (σ := σ) (subM := subM) (D := D)) rSrc .stay regs T 0
  simp only [KTMShift.delta_stay, add_zero, min_self, max_self] at h1
  have h2 := KTMProg.runs_loadReg (K := K) (bo := bo) (Γ := ExtSym σ subM) (blank := .blank)
    rDst .stay regs (Function.update T 0 (.inr (regs rSrc))) 0 (Function.update_self _ _ _)
  simp only [KTMShift.delta_stay, add_zero, min_self, max_self] at h2
  exact runs_runAtZero hT _ (h1.seq h2)

/-- Apply in-place register arithmetic `regs rDst ← op.apply (regs rDst) (regs rSrc)`. -/
def extBinArithReg (op : KTMArithOp) (rDst rSrc : ExtReg σ subM D) : ExtProg σ subM D :=
  runAtZero <|
    (KTMProg.restoreFromReg rDef rDst .stay).seq <|
    (KTMProg.arithK op rSrc .stay).seq <|
    KTMProg.loadReg rDst .stay

theorem runs_extBinArithReg {xs : List K} {m : ℕ} {vals : List ℕ}
    {T : ℤ → ExtSym σ subM ⊕ K} (hT : ExtTape xs m vals T)
    (regs : ExtReg σ subM D → K) (op : KTMArithOp) (rDst rSrc : ExtReg σ subM D) :
    let wEnd := extWEnd (σ := σ) (subM := subM) xs m vals
    ∃ t : ℕ, (extBinArithReg op rDst rSrc).Runs regs T wEnd
      (Function.update regs rDst (op.apply (regs rDst) (regs rSrc))) T wEnd (-1) wEnd t := by
  have h1 := KTMProg.runs_restoreFromReg (K := K) (bo := bo) (Γ := ExtSym σ subM) (blank := .blank)
    (rDef (σ := σ) (subM := subM) (D := D)) rDst .stay regs T 0
  simp only [KTMShift.delta_stay, add_zero, min_self, max_self] at h1
  have h2 := KTMProg.runs_arithK (K := K) (bo := bo) (Γ := ExtSym σ subM) (blank := .blank)
    op rSrc .stay regs (Function.update T 0 (.inr (regs rDst))) 0 (Function.update_self _ _ _)
  simp only [KTMShift.delta_stay, add_zero, min_self, max_self, Function.update_idem] at h2
  have h3 := KTMProg.runs_loadReg (K := K) (bo := bo) (Γ := ExtSym σ subM) (blank := .blank)
    rDst .stay regs (Function.update T 0 (.inr (op.apply (regs rDst) (regs rSrc)))) 0
    (Function.update_self _ _ _)
  simp only [KTMShift.delta_stay, add_zero, min_self, max_self] at h3
  exact runs_runAtZero hT _ (h1.seq (h2.seq h3))

omit [CommSemiring K] in
private theorem allowsOp_le_of_nle (hop : bo.AllowsOp .nle) : bo.AllowsOp .le := by
  cases bo with
  | ordered => exact BranchOrder.allowsOp_ordered .le
  | unordered => exact False.elim (BranchOrder.not_allowsOp_unordered_nle hop)

/-- Apply register comparison `regs rDst ← bo.relChar op (regs rDst) (regs rSrc)`. -/
def extBinCmpReg (op : RelOp) (hop : bo.AllowsOp op) (rDst rSrc : ExtReg σ subM D) :
    ExtProg σ subM D :=
  let cmpStep : ExtProg σ subM D :=
    match op, hop with
    | .eq, _ => KTMProg.iteK .eq bo.allowsOp_eq rSrc
        (KTMProg.writeConst rDef 1 .stay) (KTMProg.writeConst rDef 0 .stay)
    | .neq, _ => KTMProg.iteK .eq bo.allowsOp_eq rSrc
        (KTMProg.writeConst rDef 0 .stay) (KTMProg.writeConst rDef 1 .stay)
    | .le, h => KTMProg.iteK .le h rSrc
        (KTMProg.writeConst rDef 1 .stay) (KTMProg.writeConst rDef 0 .stay)
    | .nle, h => KTMProg.iteK .le (allowsOp_le_of_nle h) rSrc
        (KTMProg.writeConst rDef 0 .stay) (KTMProg.writeConst rDef 1 .stay)
  runAtZero <|
    (KTMProg.restoreFromReg rDef rDst .stay).seq <|
    cmpStep.seq <|
    KTMProg.loadReg rDst .stay

theorem runs_extBinCmpReg {xs : List K} {m : ℕ} {vals : List ℕ}
    {T : ℤ → ExtSym σ subM ⊕ K} (hT : ExtTape xs m vals T)
    (regs : ExtReg σ subM D → K) (op : RelOp) (hop : bo.AllowsOp op)
    (rDst rSrc : ExtReg σ subM D) :
    let wEnd := extWEnd (σ := σ) (subM := subM) xs m vals
    ∃ t : ℕ, (extBinCmpReg op hop rDst rSrc).Runs regs T wEnd
      (Function.update regs rDst (bo.relChar op (regs rDst) (regs rSrc))) T wEnd (-1) wEnd t := by
  classical
  have h1 := KTMProg.runs_restoreFromReg (K := K) (bo := bo) (Γ := ExtSym σ subM) (blank := .blank)
    (rDef (σ := σ) (subM := subM) (D := D)) rDst .stay regs T 0
  simp only [KTMShift.delta_stay, add_zero, min_self, max_self] at h1
  have hW (c : K) : (KTMProg.writeConst (K := K) (bo := bo) (Γ := ExtSym σ subM) (blank := .blank)
      (rDef (σ := σ) (subM := subM) (D := D)) c .stay).Runs regs
      (Function.update T 0 (.inr (regs rDst))) 0 regs (Function.update T 0 (.inr c)) 0 0 0 1 := by
    simpa [KTMShift.delta_stay, Function.update_idem] using
      KTMProg.runs_writeConst (K := K) (bo := bo) (Γ := ExtSym σ subM) (blank := .blank)
        (rDef (σ := σ) (subM := subM) (D := D)) c .stay regs
        (Function.update T 0 (.inr (regs rDst))) 0
  have hLoad' (c : K) : (KTMProg.loadReg (K := K) (bo := bo) (Γ := ExtSym σ subM) (blank := .blank)
      rDst .stay).Runs regs (Function.update T 0 (.inr c)) 0 (Function.update regs rDst c)
      (Function.update T 0 (.inr c)) 0 0 0 1 := by
    simpa only [KTMShift.delta_stay, add_zero, min_self, max_self] using
      KTMProg.runs_loadReg (K := K) (bo := bo) (Γ := ExtSym σ subM) (blank := .blank) rDst .stay
        regs (Function.update T 0 (.inr c)) 0 (Function.update_self _ _ _)
  have hRun (rop : KTMRelOp) (hrop : bo.AllowsOp rop.toRelOp) (cT cF : K) :
      ∃ t : ℕ, (runAtZero <| (KTMProg.restoreFromReg rDef rDst .stay).seq <|
        (KTMProg.iteK rop hrop rSrc (KTMProg.writeConst rDef cT .stay)
          (KTMProg.writeConst rDef cF .stay)).seq <| KTMProg.loadReg rDst .stay).Runs
        regs T (extWEnd (σ := σ) (subM := subM) xs m vals)
        (Function.update regs rDst
          (if bo.evalRel rop.toRelOp (regs rDst) (regs rSrc) then cT else cF))
        T (extWEnd (σ := σ) (subM := subM) xs m vals) (-1)
        (extWEnd (σ := σ) (subM := subM) xs m vals) t := by
    by_cases hr : bo.evalRel rop.toRelOp (regs rDst) (regs rSrc)
    · have h2 := KTMProg.runs_iteK_true rop hrop rSrc (KTMProg.writeConst rDef cT .stay)
        (KTMProg.writeConst rDef cF .stay) (Function.update_self 0 (.inr (regs rDst)) T) hr (hW cT)
      simp only [min_self, max_self] at h2
      simpa [hr] using runs_runAtZero hT _ (h1.seq (h2.seq (hLoad' cT)))
    · have h2 := KTMProg.runs_iteK_false rop hrop rSrc (KTMProg.writeConst rDef cT .stay)
        (KTMProg.writeConst rDef cF .stay) (Function.update_self 0 (.inr (regs rDst)) T) hr (hW cF)
      simp only [min_self, max_self] at h2
      simpa [hr] using runs_runAtZero hT _ (h1.seq (h2.seq (hLoad' cF)))
  dsimp only [extBinCmpReg]
  cases op with
  | eq =>
    have hEq : (if bo.evalRel .eq (regs rDst) (regs rSrc) then (1 : K) else 0) =
        bo.relChar .eq (regs rDst) (regs rSrc) := by
      by_cases hr : bo.evalRel .eq (regs rDst) (regs rSrc) <;>
        simp [hr, BranchOrder.relChar_eq_one_of, BranchOrder.relChar_eq_zero_of]
    rw [← hEq]; exact hRun .eq bo.allowsOp_eq 1 0
  | neq =>
    have hEq : (if bo.evalRel .eq (regs rDst) (regs rSrc) then (0 : K) else 1) =
        bo.relChar .neq (regs rDst) (regs rSrc) := by
      by_cases hr : bo.evalRel .eq (regs rDst) (regs rSrc)
      · simp [hr, BranchOrder.relChar_eq_zero_of bo (by
          rw [BranchOrder.evalRel_neq]; exact not_not.mpr ((BranchOrder.evalRel_eq bo _ _).mp hr))]
      · simp [hr, BranchOrder.relChar_eq_one_of bo (by
          rw [BranchOrder.evalRel_neq]; exact fun h => hr ((BranchOrder.evalRel_eq bo _ _).mpr h))]
    rw [← hEq]; exact hRun .eq bo.allowsOp_eq 0 1
  | le =>
    have hEq : (if bo.evalRel .le (regs rDst) (regs rSrc) then (1 : K) else 0) =
        bo.relChar .le (regs rDst) (regs rSrc) := by
      by_cases hr : bo.evalRel .le (regs rDst) (regs rSrc) <;>
        simp [hr, BranchOrder.relChar_eq_one_of, BranchOrder.relChar_eq_zero_of]
    rw [← hEq]; exact hRun .le hop 1 0
  | nle =>
    cases bo with
    | unordered => exact False.elim (BranchOrder.not_allowsOp_unordered_nle hop)
    | ordered =>
      have hEq : (if (BranchOrder.ordered (K := K)).evalRel .le (regs rDst) (regs rSrc)
          then (0 : K) else 1) =
          (BranchOrder.ordered (K := K)).relChar .nle (regs rDst) (regs rSrc) := by
        by_cases hr : (BranchOrder.ordered (K := K)).evalRel .le (regs rDst) (regs rSrc)
        · simp only [hr, ↓reduceIte]
          exact (BranchOrder.relChar_eq_zero_of (BranchOrder.ordered (K := K)) (by
            rw [BranchOrder.evalRel_ordered_nle]
            exact not_not.mpr ((BranchOrder.evalRel_ordered_le _ _).mp hr))).symm
        · simp only [hr, ↓reduceIte]
          exact (BranchOrder.relChar_eq_one_of (BranchOrder.ordered (K := K)) (by
            rw [BranchOrder.evalRel_ordered_nle]
            exact fun h => hr ((BranchOrder.evalRel_ordered_le _ _).mpr h))).symm
      rw [← hEq]; exact hRun .le (allowsOp_le_of_nle hop) 0 1

/-! ### Part 4: Unary Slot Navigation, Copying, Multiplication, and Comparison -/

/-- Exact value of slot `k` (`0 ↦ m`, `k + 1 ↦ vals[k]`). -/
@[expose] def slotVal (m : ℕ) (vals : List ℕ) : ℕ → ℕ
  | 0 => m
  | k + 1 => vals.getD k 0

@[simp] theorem slotVal_zero (m : ℕ) (vals : List ℕ) : slotVal m vals 0 = m := rfl

@[simp] theorem slotVal_succ (m : ℕ) (vals : List ℕ) (k : ℕ) :
    slotVal m vals (k + 1) = vals.getD k 0 := rfl

/-- Exact tape position of the delimiter immediately left of slot `k` (`.inputEnd` for `k = 0`,
and the `k`-th `.sep` for `1 ≤ k ≤ vals.length`). -/
@[expose] def slotDelimPos (xs : List K) (m : ℕ) (vals : List ℕ) : ℕ → ℤ
  | 0 => (xs.length : ℤ) + 1
  | k + 1 => (xs.length : ℤ) + 2 + ((slotsList (σ := σ) (subM := subM) m (vals.take k)).length : ℤ)

@[simp] theorem slotDelimPos_zero (xs : List K) (m : ℕ) (vals : List ℕ) :
    slotDelimPos (σ := σ) (subM := subM) xs m vals 0 = (xs.length : ℤ) + 1 := rfl

@[simp] theorem slotDelimPos_succ (xs : List K) (m : ℕ) (vals : List ℕ) (k : ℕ) :
    slotDelimPos (σ := σ) (subM := subM) xs m vals (k + 1) =
      (xs.length : ℤ) + 2 + ((slotsList (σ := σ) (subM := subM) m (vals.take k)).length : ℤ) := rfl

private theorem slotsList_take_split (m : ℕ) (vals : List ℕ) {k : ℕ} (hk : k < vals.length) :
    slotsList (σ := σ) (subM := subM) m vals =
      slotsList m (vals.take k) ++ (.sep :: List.replicate (vals[k]'hk) .uOne) ++
        ((vals.drop (k + 1)).flatMap fun v => .sep :: List.replicate v .uOne) := by
  have hsp : vals = vals.take k ++ (vals[k]'hk :: vals.drop (k + 1)) := by
    have h := (List.take_append_drop k vals).symm
    rw [← List.cons_getElem_drop_succ (h := hk)] at h
    exact h
  simp only [slotsList]
  conv_lhs => rw [hsp]
  simp only [List.flatMap_append, List.flatMap_cons, List.append_assoc]

/-- Navigate left from `wEnd` to the first cell of slot `k` (`k = 0` for `m`, `1 ≤ k ≤ d` for
slot `k` in a `d`-slot tape). -/
def gotoSlotFromEnd (d k : ℕ) : ExtProg σ subM D :=
  if k = 0 then
    (KTMProg.scanLeft rDef (extIsSym .inputEnd)).seq (KTMProg.move rDef .left)
  else
    let rec backSeps : ℕ → ExtProg σ subM D
      | 0 => KTMProg.nop
      | n + 1 =>
        (KTMProg.move rDef .right).seq <|
        (KTMProg.scanLeft rDef (extIsSym .sep)).seq (backSeps n)
    (backSeps (d - k + 1)).seq (KTMProg.move rDef .left)

private theorem runs_backSeps_aux {xs : List K} {m : ℕ} {vals : List ℕ}
    {T : ℤ → ExtSym σ subM ⊕ K} (hT : ExtTape xs m vals T)
    (regs : ExtReg σ subM D → K) (n : ℕ) :
    ∀ (idx : ℕ), idx ≤ vals.length → n ≤ idx →
      let pStart : ℤ :=
        if idx = vals.length then extWEnd (σ := σ) (subM := subM) xs m vals
        else slotDelimPos (σ := σ) (subM := subM) xs m vals (idx + 1)
      let pEnd : ℤ :=
        if idx - n = vals.length then extWEnd (σ := σ) (subM := subM) xs m vals
        else slotDelimPos (σ := σ) (subM := subM) xs m vals (idx - n + 1)
      ∃ t : ℕ,
        (gotoSlotFromEnd.backSeps (σ := σ) (subM := subM) (D := D) n).Runs regs T pStart regs T
          pEnd ((xs.length : ℤ) + 1) (extWEnd (σ := σ) (subM := subM) xs m vals) t := by
  induction n with
  | zero =>
    intro idx hidx _
    dsimp only
    simp only [Nat.sub_zero]
    have hpB : (xs.length : ℤ) + 1 ≤
        (if h : idx = vals.length then extWEnd (σ := σ) (subM := subM) xs m vals
         else slotDelimPos (σ := σ) (subM := subM) xs m vals (idx + 1)) ∧
        (if h : idx = vals.length then extWEnd (σ := σ) (subM := subM) xs m vals
         else slotDelimPos (σ := σ) (subM := subM) xs m vals (idx + 1)) ≤
        extWEnd (σ := σ) (subM := subM) xs m vals := by
      split_ifs with he
      · have := hT.wEnd_gt_inEnd; omega
      · dsimp only [slotDelimPos, extWEnd]
        have hle : (slotsList (σ := σ) (subM := subM) m (vals.take idx)).length ≤
            (slotsList (σ := σ) (subM := subM) m vals).length := by
          have hsp := slotsList_take_split (σ := σ) (subM := subM) m vals (k := idx) (by omega)
          rw [hsp]; simp
        omega
    exact ⟨0, (KTMProg.runs_nop regs T _).mono_band hpB.1 hpB.2⟩
  | succ n ih =>
    intro idx hidx hn
    dsimp only
    have hidxPos : 1 ≤ idx := by omega
    set k := idx - 1
    have hk : k < vals.length := by omega
    have hsp := slotsList_take_split (σ := σ) (subM := subM) m vals hk
    set pStart : ℤ :=
      if h : idx = vals.length then extWEnd (σ := σ) (subM := subM) xs m vals
      else slotDelimPos (σ := σ) (subM := subM) xs m vals (idx + 1)
    set pSep : ℤ := slotDelimPos (σ := σ) (subM := subM) xs m vals (k + 1)
    have hpDiff : pStart = pSep + 1 + (vals[k]'hk : ℤ) := by
      dsimp only [pStart, pSep, slotDelimPos, extWEnd]
      split_ifs with he
      · have hdrop : vals.drop (k + 1) = [] := List.drop_eq_nil_of_le (by omega)
        rw [hsp, hdrop]
        simp only [List.flatMap_nil, List.append_nil, List.length_append, List.length_cons,
          List.length_replicate]
        omega
      · have htk : vals.take idx = vals.take k ++ [vals[k]'hk] := by
          have : idx = k + 1 := by omega
          rw [this, List.take_succ_eq_append_getElem hk]
        rw [htk, slotsList_append_singleton]
        simp only [List.length_append, List.length_cons, List.length_replicate]
        omega
    have hpSep_lt : pSep < extWEnd (σ := σ) (subM := subM) xs m vals := by
      have hlen : (slotsList (σ := σ) (subM := subM) m (vals.take k)).length <
          (slotsList (σ := σ) (subM := subM) m vals).length := by
        rw [hsp]; simp
      dsimp only [pSep, slotDelimPos, extWEnd]; omega
    have hpStart_le : pStart ≤ extWEnd (σ := σ) (subM := subM) xs m vals := by
      dsimp only [pStart]; split_ifs with he
      · exact le_refl _
      · have hsp2 := slotsList_take_split (σ := σ) (subM := subM) m vals (k := idx) (by omega)
        have hlen : (slotsList (σ := σ) (subM := subM) m (vals.take idx)).length ≤
            (slotsList (σ := σ) (subM := subM) m vals).length := by
          rw [hsp2]; simp
        dsimp only [slotDelimPos, extWEnd]; omega
    have h1 := (KTMProg.runs_move (K := K) (bo := bo) (Γ := ExtSym σ subM) (blank := .blank)
      (rDef (σ := σ) (subM := subM) (D := D)) .right regs T pStart).mono_band
      (lo' := (xs.length : ℤ) + 1) (hi' := extWEnd (σ := σ) (subM := subM) xs m vals)
      (by dsimp only [pSep, slotDelimPos] at hpDiff ⊢; simp; omega)
      (by simp; omega)
    simp only [KTMShift.delta_right] at h1
    have hAtSep : T pSep = .inl .sep := by
      set off := (slotsList (σ := σ) (subM := subM) m (vals.take k)).length
      have hoff : off < (slotsList (σ := σ) (subM := subM) m vals).length := by
        rw [hsp]; simp [off]
      have hget : (slotsList (σ := σ) (subM := subM) m vals)[off]'hoff = .sep := by
        simp only [hsp, List.append_assoc]
        rw [List.getElem_append_right (le_refl _)]
        simp
      dsimp only [pSep, slotDelimPos]
      rw [hT.hslots off hoff, hget]
    have hMidU : ∀ j : ℕ, j < vals[k]'hk → T (pSep + 1 + (j : ℤ)) = .inl .uOne := fun j hj => by
      set off := (slotsList (σ := σ) (subM := subM) m (vals.take k)).length
      have hoff : off + 1 + j < (slotsList (σ := σ) (subM := subM) m vals).length := by
        rw [hsp]; simp [off]; omega
      have hget : (slotsList (σ := σ) (subM := subM) m vals)[off + 1 + j]'hoff = .uOne := by
        simp only [hsp, List.append_assoc]
        rw [List.getElem_append_right (by dsimp only [off]; omega)]
        simp only [off, show off + 1 + j - off = j + 1 by omega, List.cons_append,
          List.getElem_cons_succ]
        rw [List.getElem_append_left (by simp [hj]), List.getElem_replicate]
      dsimp only [pSep, slotDelimPos]
      rw [show (xs.length : ℤ) + 2 + (off : ℤ) + 1 + (j : ℤ) =
          (xs.length : ℤ) + 2 + ((off + 1 + j : ℕ) : ℤ) by omega, hT.hslots _ hoff, hget]
    have h2 := KTMProg.runs_scanLeft (K := K) (bo := bo) (blank := .blank)
      (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .sep) regs T (pStart - 1) (vals[k]'hk)
      (fun j hj => by
        rw [show pStart - 1 - (j : ℤ) = pSep + 1 + ((vals[k]'hk - 1 - j : ℕ) : ℤ) by omega,
          hMidU (vals[k]'hk - 1 - j) (by omega)]
        simp [extIsSym])
      (by rw [show pStart - 1 - (vals[k]'hk : ℤ) = pSep by omega, hAtSep]; simp [extIsSym])
    rw [show pStart - 1 - (vals[k]'hk : ℤ) = pSep by omega] at h2
    have h2' := h2.mono_band (lo' := (xs.length : ℤ) + 1)
      (hi' := extWEnd (σ := σ) (subM := subM) xs m vals)
      (by dsimp only [pSep, slotDelimPos]; omega) (by omega)
    obtain ⟨tR, hR⟩ := ih k (by omega) (by omega)
    have hneK : k ≠ vals.length := by omega
    have hEqSub : k - n = idx - (n + 1) := by omega
    simp only [hneK, hEqSub] at hR
    rw [show pStart + -1 = pStart - 1 by omega] at h1
    exact ⟨_, h1.seq (h2'.seq hR)⟩

theorem runs_gotoSlotFromEnd {xs : List K} {m : ℕ} {vals : List ℕ}
    {T : ℤ → ExtSym σ subM ⊕ K} (hT : ExtTape xs m vals T)
    (regs : ExtReg σ subM D → K) (k : ℕ) (hk : k ≤ vals.length) :
    let wEnd := extWEnd (σ := σ) (subM := subM) xs m vals
    let pSlot := slotDelimPos (σ := σ) (subM := subM) xs m vals k + 1
    ∃ t : ℕ, (gotoSlotFromEnd (σ := σ) (subM := subM) (D := D) vals.length k).Runs
      regs T wEnd regs T pSlot ((xs.length : ℤ) + 1) wEnd t := by
  dsimp only
  set wEnd := extWEnd (σ := σ) (subM := subM) xs m vals
  have hwGt := hT.wEnd_gt_inEnd
  by_cases hk0 : k = 0
  · subst hk0
    unfold gotoSlotFromEnd; simp only [↓reduceIte, slotDelimPos]
    set d := (wEnd - ((xs.length : ℤ) + 1)).toNat
    have hd : wEnd - (d : ℤ) = (xs.length : ℤ) + 1 := by omega
    have h1 := KTMProg.runs_scanLeft (K := K) (bo := bo) (blank := .blank)
      (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .inputEnd) regs T wEnd d
      (fun j hj => by
        have hne := hT.ne_inputEnd_of_gt (i := wEnd - (j : ℤ)) (by omega)
        rcases hc : T (wEnd - (j : ℤ)) with g | a
        · simp only [extIsSym, decide_eq_false_iff_not]; intro he; exact hne (by rw [hc, he])
        · rfl)
      (by rw [hd, hT.hat_inEnd]; simp [extIsSym])
    rw [hd] at h1
    have h2 := (KTMProg.runs_move (K := K) (bo := bo) (Γ := ExtSym σ subM) (blank := .blank)
      (rDef (σ := σ) (subM := subM) (D := D)) .left regs T ((xs.length : ℤ) + 1)).mono_band
      (lo' := (xs.length : ℤ) + 1) (hi' := wEnd) (by simp) (by simp; omega)
    simp only [KTMShift.delta_left] at h2
    exact ⟨_, h1.seq h2⟩
  · unfold gotoSlotFromEnd; simp only [hk0, ↓reduceIte]
    obtain ⟨t1, h1⟩ := runs_backSeps_aux (D := D) hT regs (vals.length - k + 1) vals.length
      (le_refl _) (by omega)
    have hne : vals.length - (vals.length - k + 1) ≠ vals.length := by omega
    have hEq : vals.length - (vals.length - k + 1) + 1 = k := by omega
    simp only [hne, hEq] at h1
    have hpGe : (xs.length : ℤ) + 1 ≤ slotDelimPos (σ := σ) (subM := subM) xs m vals k := by
      cases k with
      | zero => exact False.elim (hk0 rfl)
      | succ k' => dsimp only [slotDelimPos]; omega
    have hpLt : slotDelimPos (σ := σ) (subM := subM) xs m vals k < wEnd := by
      cases k with
      | zero => exact False.elim (hk0 rfl)
      | succ k' =>
        have hlen : (slotsList (σ := σ) (subM := subM) m (vals.take k')).length <
            (slotsList (σ := σ) (subM := subM) m vals).length := by
          rw [slotsList_take_split (σ := σ) (subM := subM) m vals (k := k') (by omega)]; simp
        dsimp only [slotDelimPos, wEnd, extWEnd]; omega
    have h2 := (KTMProg.runs_move (K := K) (bo := bo) (Γ := ExtSym σ subM) (blank := .blank)
      (rDef (σ := σ) (subM := subM) (D := D)) .left regs T
      (slotDelimPos (σ := σ) (subM := subM) xs m vals k)).mono_band
      (lo' := (xs.length : ℤ) + 1) (hi' := wEnd) (by simp; omega) (by simp; omega)
    simp only [KTMShift.delta_left] at h2
    exact ⟨_, h1.seq h2⟩

/-- Helper: tape patch for scratch symbols right of `wEnd`. -/
@[expose] def extPatch (T : ℤ → ExtSym σ subM ⊕ K) (p : ℤ) (l : List (ExtSym σ subM ⊕ K)) :
    ℤ → ExtSym σ subM ⊕ K :=
  fun i => if h : p ≤ i ∧ i < p + (l.length : ℤ) then l[(i - p).toNat]'(by omega) else T i

theorem extPatch_nil (T : ℤ → ExtSym σ subM ⊕ K) (p : ℤ) : extPatch T p [] = T := by
  funext i; dsimp only [extPatch]
  split_ifs with h
  · simp at h; omega
  · rfl

theorem extPatch_lt (T : ℤ → ExtSym σ subM ⊕ K) (p : ℤ) (l : List (ExtSym σ subM ⊕ K))
    {i : ℤ} (hi : i < p) : extPatch T p l i = T i := by
  dsimp only [extPatch]
  have h : ¬ (p ≤ i ∧ i < p + (l.length : ℤ)) := by omega
  simp only [h, ↓reduceDIte]

theorem extPatch_ge (T : ℤ → ExtSym σ subM ⊕ K) (p : ℤ) (l : List (ExtSym σ subM ⊕ K))
    {i : ℤ} (hi : p + (l.length : ℤ) ≤ i) : extPatch T p l i = T i := by
  dsimp only [extPatch]
  have h : ¬ (p ≤ i ∧ i < p + (l.length : ℤ)) := by omega
  simp only [h, ↓reduceDIte]

theorem extPatch_mem (T : ℤ → ExtSym σ subM ⊕ K) (p : ℤ) (l : List (ExtSym σ subM ⊕ K))
    {k : ℕ} (hk : k < l.length) : extPatch T p l (p + (k : ℤ)) = l[k]'hk := by
  dsimp only [extPatch]
  have h : p ≤ p + (k : ℤ) ∧ p + (k : ℤ) < p + (l.length : ℤ) := by omega
  simp only [h, and_self, ↓reduceDIte]
  congr 1; omega

theorem extPatch_update_end (T : ℤ → ExtSym σ subM ⊕ K) (p : ℤ) (l : List (ExtSym σ subM ⊕ K))
    (x : ExtSym σ subM ⊕ K) :
    Function.update (extPatch T p l) (p + (l.length : ℤ)) x = extPatch T p (l ++ [x]) := by
  funext i
  by_cases hi : i = p + (l.length : ℤ)
  · subst hi
    rw [Function.update_self]
    have hm := extPatch_mem T p (l ++ [x]) (k := l.length) (by simp)
    simpa using hm.symm
  · rw [Function.update_of_ne hi]
    by_cases h1 : p ≤ i ∧ i < p + (l.length : ℤ)
    · set k := (i - p).toNat
      have hk : k < l.length := by omega
      rw [show i = p + (k : ℤ) by omega, extPatch_mem T p l hk,
        extPatch_mem T p (l ++ [x]) (by simp; omega), List.getElem_append_left hk]
    · by_cases hlt : i < p
      · rw [extPatch_lt T p l hlt, extPatch_lt T p (l ++ [x]) hlt]
      · rw [extPatch_ge T p l (by omega), extPatch_ge T p (l ++ [x]) (by simp; omega)]

/-- Append a unary copy of slot `k` (`v = slotVal m vals k` copies of `.uOne`) at the first
`.blank` right of `wEnd`, starting and ending at `wEnd`. -/
def appendSlotAtBlank (d k : ℕ) : ExtProg σ subM D :=
  (gotoSlotFromEnd d k).seq <|
  (KTMProg.whileCell rDef (extIsSym .uOne) <|
    (KTMProg.writeSym rDef .uMark .left).seq <|
    (KTMProg.scanRight rDef (extIsSym .blank)).seq <|
    (KTMProg.writeSym rDef .uOne .right).seq <|
    (KTMProg.scanLeft rDef (extIsSym .uMark)).seq <|
    KTMProg.move rDef .left).seq <|
  (KTMProg.move rDef .right).seq <|
  (KTMProg.whileCell rDef (extIsSym .uMark) (KTMProg.writeSym rDef .uOne .right)).seq <|
  KTMProg.scanRight rDef (extIsSym .workEnd)

theorem slot_cells_spec {xs : List K} {m : ℕ} {vals : List ℕ}
    {T : ℤ → ExtSym σ subM ⊕ K} (hT : ExtTape xs m vals T) {k : ℕ} (hk : k ≤ vals.length) :
    let pD := slotDelimPos (σ := σ) (subM := subM) xs m vals k
    let v := slotVal m vals k
    T pD ≠ .inl .uMark ∧
    (∀ j : ℕ, j < v → T (pD + 1 + (j : ℤ)) = .inl .uOne) ∧
    T (pD + 1 + (v : ℤ)) ≠ .inl .uOne ∧
    pD + 1 + (v : ℤ) ≤ extWEnd (σ := σ) (subM := subM) xs m vals := by
  cases k with
  | zero =>
    dsimp only [slotDelimPos, slotVal, extWEnd]
    refine ⟨by rw [hT.hat_inEnd]; simp, fun j hj => ?_, ?_, ?_⟩
    · have hj' : j < (slotsList (σ := σ) (subM := subM) m vals).length := by
        simp [slotsList]; omega
      rw [show (xs.length : ℤ) + 1 + 1 + (j : ℤ) = (xs.length : ℤ) + 2 + (j : ℤ) by omega,
        hT.hslots j hj']
      simp only [slotsList]
      rw [List.getElem_append_left (by simp [hj]), List.getElem_replicate]
    · cases vals with
      | nil =>
        have heq : (xs.length : ℤ) + 1 + 1 + (m : ℤ) =
            extWEnd (σ := σ) (subM := subM) xs m [] := by
          dsimp only [extWEnd, slotsList]; simp; omega
        rw [heq, hT.hat_wEnd]; simp
      | cons v₀ tl =>
        have hm' : m < (slotsList (σ := σ) (subM := subM) m (v₀ :: tl)).length := by
          simp [slotsList]
        rw [show (xs.length : ℤ) + 1 + 1 + (m : ℤ) = (xs.length : ℤ) + 2 + (m : ℤ) by omega,
          hT.hslots m hm']
        simp only [slotsList]
        rw [List.getElem_append_right (by simp)]
        simp
    · have hlen : m ≤ (slotsList (σ := σ) (subM := subM) m vals).length := by simp [slotsList]
      omega
  | succ k' =>
    have hk' : k' < vals.length := by omega
    have hsp := slotsList_take_split (σ := σ) (subM := subM) m vals hk'
    set off := (slotsList (σ := σ) (subM := subM) m (vals.take k')).length
    have hval : slotVal m vals (k' + 1) = vals[k']'hk' := by
      simp [slotVal, List.getD_eq_getElem?_getD, hk']
    dsimp only [slotDelimPos]
    rw [hval]
    refine ⟨?_, fun j hj => ?_, ?_, ?_⟩
    · exact hT.ne_uMark _
    · have hoff : off + 1 + j < (slotsList (σ := σ) (subM := subM) m vals).length := by
        rw [hsp]; simp [off]; omega
      rw [show (xs.length : ℤ) + 2 + (off : ℤ) + 1 + (j : ℤ) =
          (xs.length : ℤ) + 2 + ((off + 1 + j : ℕ) : ℤ) by omega, hT.hslots _ hoff]
      simp only [hsp, List.append_assoc]
      rw [List.getElem_append_right (by dsimp only [off]; omega)]
      simp only [off, show off + 1 + j - off = j + 1 by omega, List.cons_append,
        List.getElem_cons_succ]
      rw [List.getElem_append_left (by simp [hj]), List.getElem_replicate]
    · by_cases hlast : k' + 1 = vals.length
      · have hdrop : vals.drop (k' + 1) = [] := List.drop_eq_nil_of_le (by omega)
        have heq : (xs.length : ℤ) + 2 + (off : ℤ) + 1 + (vals[k']'hk' : ℤ) =
            extWEnd (σ := σ) (subM := subM) xs m vals := by
          dsimp only [extWEnd]; rw [hsp, hdrop]
          simp only [List.flatMap_nil, List.append_nil, List.length_append, List.length_cons,
            List.length_replicate, off]; omega
        rw [heq, hT.hat_wEnd]; simp
      · obtain ⟨vnext, tl, hdrop⟩ : ∃ vnext tl, vals.drop (k' + 1) = vnext :: tl := by
          cases hd : vals.drop (k' + 1) with
          | nil =>
            have : vals.length ≤ k' + 1 := List.drop_eq_nil_iff.mp hd
            omega
          | cons a b => exact ⟨a, b, rfl⟩
        have hoff : off + 1 + vals[k']'hk' < (slotsList (σ := σ) (subM := subM) m vals).length := by
          rw [hsp, hdrop]; simp [off]; omega
        rw [show (xs.length : ℤ) + 2 + (off : ℤ) + 1 + (vals[k']'hk' : ℤ) =
            (xs.length : ℤ) + 2 + ((off + 1 + vals[k']'hk' : ℕ) : ℤ) by omega, hT.hslots _ hoff]
        simp only [hsp, hdrop, List.flatMap_cons, List.append_assoc]
        rw [List.getElem_append_right (by dsimp only [off]; omega)]
        simp only [off, show off + 1 + vals[k']'hk' - off = vals[k']'hk' + 1 by omega,
          List.cons_append, List.getElem_cons_succ]
        rw [List.getElem_append_right (by simp)]
        simp
    · have hlen : off + 1 + vals[k']'hk' ≤ (slotsList (σ := σ) (subM := subM) m vals).length := by
        rw [hsp]; simp [off]; omega
      dsimp only [extWEnd]; omega

private theorem cleanEval_congr_tape {Γ : Type} [Fintype Γ] [DecidableEq Γ] {blank : Γ}
    {R : Type} [Fintype R] [DecidableEq R] {S : Type} [Fintype S] [DecidableEq S]
    {F : KTMFlow K bo Γ blank R S} {lo hi : ℤ} {s : Option S}
    {regs regsFin : R → K} {T₁ T₁' : ℤ → Γ ⊕ K} {h hFin : ℤ} {t : ℕ}
    (he : F.CleanEval lo hi s regs T₁ h regsFin T₁' hFin t)
    {T₂ : ℤ → Γ ⊕ K} (hEq : ∀ i : ℤ, lo ≤ i → i ≤ hi → T₂ i = T₁ i) :
    F.CleanEval lo hi s regs T₂ h regsFin
      (fun i => if lo ≤ i ∧ i ≤ hi then T₁' i else T₂ i) hFin t := by
  classical
  induction he generalizing T₂ with
  | exit regs T₁ h h1 h2 =>
    have hfun : (fun i => if lo ≤ i ∧ i ≤ hi then T₁ i else T₂ i) = T₂ := by
      funext i; split_ifs with hb
      · exact (hEq i hb.1 hb.2).symm
      · rfl
    rw [hfun]; exact .exit regs T₂ h h1 h2
  | @step s regs regsFin T₁ T₁' h hFin t h1 h2 hc _ ih =>
    rcases hcell₁ : T₁ h with g | a
    · have hcell₂ : T₂ h = .inl g := by rw [hEq h h1 h2, hcell₁]
      obtain ⟨ns, wr, rs, sh, hd, hrs, hwr⟩ := (KTMFlow.cleanExitStep_inl_iff hcell₁).mp hc
      subst hrs
      have hc₂ : F.CleanExitStep s regs T₂ h :=
        (KTMFlow.cleanExitStep_inl_iff hcell₂).mpr ⟨ns, wr, ∅, sh, hd, rfl, hwr⟩
      rw [KTMFlow.stepAbs_inl hcell₁ hd hwr] at ih
      have hTnext : ∀ i : ℤ, lo ≤ i → i ≤ hi →
          KTMFlow.writeSymTape wr T₂ h i = KTMFlow.writeSymTape wr T₁ h i := by
        intro i hi1 hi2
        cases wr with
        | arith op r => exact False.elim (hwr op r rfl)
        | keep => exact hEq i hi1 hi2
        | sym g' =>
          simp only [KTMFlow.writeSymTape_eq]
          by_cases hih : i = h
          · subst hih; simp
          · rw [Function.update_of_ne hih, Function.update_of_ne hih]; exact hEq i hi1 hi2
        | val c =>
          simp only [KTMFlow.writeSymTape_eq]
          by_cases hih : i = h
          · subst hih; simp
          · rw [Function.update_of_ne hih, Function.update_of_ne hih]; exact hEq i hi1 hi2
      have hTout : ∀ i : ℤ, ¬ (lo ≤ i ∧ i ≤ hi) →
          KTMFlow.writeSymTape wr T₂ h i = T₂ i := by
        intro i hnot
        have hne : i ≠ h := by omega
        cases wr with
        | arith op r => exact False.elim (hwr op r rfl)
        | keep => rfl
        | sym g' => simp [hne]
        | val c => simp [hne]
      have hEv := ih hTnext
      have hFunEq : (fun i => if lo ≤ i ∧ i ≤ hi then T₁' i else KTMFlow.writeSymTape wr T₂ h i) =
          (fun i => if lo ≤ i ∧ i ≤ hi then T₁' i else T₂ i) := by
        funext i; split_ifs with hb
        · rfl
        · exact hTout i hb
      rw [hFunEq] at hEv
      refine .step h1 h2 hc₂ ?_
      rw [KTMFlow.stepAbs_inl hcell₂ hd hwr]
      exact hEv
    · have hcell₂ : T₂ h = .inr a := by rw [hEq h h1 h2, hcell₁]
      have hc₀ := (KTMFlow.cleanExitStep_inr_iff hcell₁).mp hc
      have hc₂ : F.CleanExitStep s regs T₂ h := (KTMFlow.cleanExitStep_inr_iff hcell₂).mpr hc₀
      set b : Bool := decide (bo.evalRel (F.branchPred s).1.toRelOp a (regs (F.branchPred s).2))
      have hb : b = true ↔ bo.evalRel (F.branchPred s).1.toRelOp a (regs (F.branchPred s).2) :=
        decide_eq_true_iff
      obtain ⟨ns, wr, rs, sh, hd⟩ := hc₀ b hb
      rw [KTMFlow.stepAbs_inr hcell₁ hb hd] at ih
      have hTnext : ∀ i : ℤ, lo ≤ i → i ≤ hi →
          Function.update T₂ h (KTMFlow.writeKCell wr regs a) i =
            Function.update T₁ h (KTMFlow.writeKCell wr regs a) i := by
        intro i hi1 hi2
        by_cases hih : i = h
        · subst hih; simp
        · rw [Function.update_of_ne hih, Function.update_of_ne hih]; exact hEq i hi1 hi2
      have hEv := ih hTnext
      have hFunEq : (fun i => if lo ≤ i ∧ i ≤ hi then T₁' i
            else Function.update T₂ h (KTMFlow.writeKCell wr regs a) i) =
          (fun i => if lo ≤ i ∧ i ≤ hi then T₁' i else T₂ i) := by
        funext i; split_ifs with hb'
        · rfl
        · rw [Function.update_of_ne (by omega)]
      rw [hFunEq] at hEv
      refine .step h1 h2 hc₂ ?_
      rw [KTMFlow.stepAbs_inr hcell₂ hb hd]
      exact hEv

/-- Frame rule for `KTMProg.Runs`: if `T₂` agrees with `T₁` on the accessed band `[lo, hi]`,
then `P` runs on `T₂` producing `T₁'` inside `[lo, hi]` and preserving `T₂` outside. -/
theorem KTMProg.Runs.congr_tape {Γ : Type} [Fintype Γ] [DecidableEq Γ] {blank : Γ}
    {R : Type} [Fintype R] [DecidableEq R]
    {P : KTMProg K bo Γ blank R} {regs regsFin : R → K}
    {T₁ T₁' : ℤ → Γ ⊕ K} {h hFin lo hi : ℤ} {t : ℕ}
    (hrun : P.Runs regs T₁ h regsFin T₁' hFin lo hi t)
    {T₂ : ℤ → Γ ⊕ K} (hEq : ∀ i : ℤ, lo ≤ i → i ≤ hi → T₂ i = T₁ i) :
    P.Runs regs T₂ h regsFin (fun i => if lo ≤ i ∧ i ≤ hi then T₁' i else T₂ i) hFin lo hi t := by
  let _ : Fintype P.S := P.instFin
  let _ : DecidableEq P.S := P.instDec
  exact KTMFlow.cleanRunsTo_iff.mpr (cleanEval_congr_tape (KTMFlow.cleanRunsTo_iff.mp hrun) hEq)

theorem runs_appendSlotAtBlank {xs : List K} {m : ℕ} {vals : List ℕ}
    {T : ℤ → ExtSym σ subM ⊕ K} (hT : ExtTape xs m vals T)
    (regs : ExtReg σ subM D → K) (k : ℕ) (hk : k ≤ vals.length)
    (suf : List (ExtSym σ subM ⊕ K))
    (hsuf : ∀ x ∈ suf, x ≠ .inl .blank ∧ x ≠ .inl .uMark ∧ x ≠ .inl .workEnd) :
    let wEnd := extWEnd (σ := σ) (subM := subM) xs m vals
    let v := slotVal m vals k
    let T0 := extPatch T (wEnd + 1) suf
    let TFin := extPatch T (wEnd + 1) (suf ++ List.replicate v (.inl .uOne))
    ∃ t : ℕ, (appendSlotAtBlank (σ := σ) (subM := subM) (D := D) vals.length k).Runs
      regs T0 wEnd regs TFin wEnd ((xs.length : ℤ) + 1) (wEnd + (suf.length : ℤ) + (v : ℤ) +
        1) t := by
  dsimp only
  set wEnd := extWEnd (σ := σ) (subM := subM) xs m vals
  set v := slotVal m vals k
  set pD := slotDelimPos (σ := σ) (subM := subM) xs m vals k
  set lo : ℤ := (xs.length : ℤ) + 1
  set hi : ℤ := wEnd + (suf.length : ℤ) + (v : ℤ) + 1
  obtain ⟨hpD_ne, hSlotU, hSlotEnd, hpEnd_le⟩ := slot_cells_spec hT hk
  have hpD_ge : lo ≤ pD := by
    cases k with
    | zero => dsimp only [pD, slotDelimPos, lo]; omega
    | succ k' => dsimp only [pD, slotDelimPos, lo]; omega
  -- Step 1: `gotoSlotFromEnd` operates strictly on `[lo, wEnd]`, where `extPatch T (wEnd+1) suf =
  -- T`.
  obtain ⟨tGo, hGo⟩ := runs_gotoSlotFromEnd (D := D) hT regs k hk
  have hGo' : (gotoSlotFromEnd (σ := σ) (subM := subM) (D := D) vals.length k).Runs
      regs (extPatch T (wEnd + 1) suf) wEnd regs (extPatch T (wEnd + 1) suf) (pD +
        1) lo hi tGo := by
    have hC := hGo.congr_tape (T₂ := extPatch T (wEnd + 1) suf) fun i _ hi2 =>
      extPatch_lt T (wEnd + 1) suf (by omega)
    have hEq : (fun i => if lo ≤ i ∧ i ≤ wEnd then T i else extPatch T (wEnd + 1) suf i) =
        extPatch T (wEnd + 1) suf := by
      funext i; split_ifs with hb
      · exact (extPatch_lt T (wEnd + 1) suf (by omega)).symm
      · rfl
    rw [hEq] at hC
    exact hC.mono_band (le_refl _) (by dsimp only [hi]; omega)
  -- Step 2: copy loop marking `pD + 1 + done` with `.uMark` and writing `.uOne` at `wEnd + 1 +
  -- suf.length + done`.
  let TSt : ℕ → (ℤ → ExtSym σ subM ⊕ K) := fun done =>
    extPatch (extPatch T (pD + 1) (List.replicate done (.inl .uMark)))
      (wEnd + 1) (suf ++ List.replicate done (.inl .uOne))
  have hTSt0 : TSt 0 = extPatch T (wEnd + 1) suf := by
    simp [TSt, extPatch_nil]
  have hCopyLoop : ∀ rem done : ℕ, done + rem = v →
      ∃ t : ℕ, (KTMProg.whileCell (K := K) (bo := bo) (blank := .blank)
        (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .uOne)
        ((KTMProg.writeSym rDef .uMark .left).seq <|
         (KTMProg.scanRight rDef (extIsSym .blank)).seq <|
         (KTMProg.writeSym rDef .uOne .right).seq <|
         (KTMProg.scanLeft rDef (extIsSym .uMark)).seq <|
         KTMProg.move rDef .left)).Runs
        regs (TSt done) (pD + 1 + (done : ℤ)) regs (TSt v) (pD + 1 + (v : ℤ)) lo hi t := by
    intro rem
    induction rem with
    | zero =>
      intro done hdv
      have hdone : done = v := by omega
      subst hdone
      have hNotU : TSt v (pD + 1 + (v : ℤ)) ≠ .inl .uOne := by
        dsimp only [TSt]
        rw [extPatch_lt _ _ _ (by omega), extPatch_ge _ _ _ (by simp)]
        exact hSlotEnd
      exact ⟨1, (KTMProg.runs_whileCell_stop (K := K) (bo := bo) (blank := .blank)
        (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .uOne) _ regs (TSt v)
        (pD + 1 + (v : ℤ)) (by
          rcases hc : TSt v (pD + 1 + (v : ℤ)) with g | a
          · simp only [extIsSym, decide_eq_false_iff_not]; intro he; exact hNotU (by rw [hc, he])
          · rfl)).mono_band (lo' := lo) (hi' := hi) (by omega)
        (by dsimp only [hi]; omega)⟩
    | succ rem ih =>
      intro done hdv
      have hdl : done < v := by omega
      have hAtDone : TSt done (pD + 1 + (done : ℤ)) = .inl .uOne := by
        dsimp only [TSt]
        rw [extPatch_lt _ _ _ (by omega), extPatch_ge _ _ _ (by simp)]
        exact hSlotU done hdl
      set T1 := Function.update (TSt done) (pD + 1 + (done : ℤ)) (.inl .uMark)
      have h1 := (KTMProg.runs_writeSym (K := K) (bo := bo) (blank := .blank)
        (rDef (σ := σ) (subM := subM) (D := D)) .uMark .left regs (TSt done)
        (pD + 1 + (done : ℤ))).mono_band (lo' := lo) (hi' := hi) (by simp; omega)
        (by dsimp only [hi]; simp; omega)
      simp only [KTMShift.delta_left] at h1
      set pB : ℤ := wEnd + 1 + ((suf.length + done : ℕ) : ℤ)
      set dR : ℕ := (pB - (pD + 1 + (done : ℤ) + 1)).toNat
      have hdR : pD + 1 + (done : ℤ) + 1 + (dR : ℤ) = pB := by dsimp only [dR, pB]; omega
      have h2 : (KTMProg.scanRight (K := K) (bo := bo) (blank := .blank)
          (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .blank)).Runs
          regs T1 (pD + 1 + (done : ℤ) + 1) regs T1 pB lo hi (dR + 1) := by
        have hsc := KTMProg.runs_scanRight (K := K) (bo := bo) (blank := .blank)
          (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .blank) regs T1
          (pD + 1 + (done : ℤ) + 1) dR
          (fun j hj => by
            set pos := pD + 1 + (done : ℤ) + 1 + (j : ℤ)
            have hneD : pos ≠ pD + 1 + (done : ℤ) := by dsimp only [pos]; omega
            dsimp only [T1]; rw [Function.update_of_ne hneD]; dsimp only [TSt]
            by_cases hleW : pos ≤ wEnd
            · rw [extPatch_lt _ _ _ (by omega),
              extPatch_ge _ _ _ (by simp; dsimp only [pos]; omega)]
              have hnb := hT.ne_blank_of_pos_le_wEnd (i :=
                pos) (by dsimp only [pos, lo] at *; omega) hleW
              rcases hc : T pos with g | a
              · simp only [extIsSym, decide_eq_false_iff_not]; intro he; exact hnb (by rw [hc, he])
              · rfl
            · set u := (pos - (wEnd + 1)).toNat
              have hu : u < (suf ++ List.replicate done (Sum.inl (β := K) (ExtSym.uOne (σ :=
                σ) (subM := subM)))).length := by
                simp only [List.length_append, List.length_replicate]; dsimp only [pos, pB,
                  dR] at *; omega
              rw [show pos = wEnd + 1 + (u : ℤ) by omega, extPatch_mem _ _ _ hu]
              have hmem := List.getElem_mem hu
              have hnb : (suf ++ List.replicate done (Sum.inl (β := K) (ExtSym.uOne (σ :=
                σ) (subM := subM))))[u]'hu ≠ .inl .blank := by
                rcases List.mem_append.mp hmem with h | h
                · exact (hsuf _ h).1
                · rw [List.mem_replicate] at h; rw [h.2]; simp
              rcases hc : (suf ++ List.replicate done (Sum.inl (β := K) (ExtSym.uOne (σ :=
                σ) (subM := subM))))[u]'hu with g | a
              · simp only [extIsSym, decide_eq_false_iff_not]; intro he; exact hnb (by rw [hc, he])
              · rfl)
          (by
            rw [hdR]; dsimp only [T1]
            rw [Function.update_of_ne (by dsimp only [pB]; omega)]; dsimp only [TSt]
            rw [extPatch_ge _ _ _ (by simp; dsimp only [pB]; omega),
              extPatch_ge _ _ _ (by simp; dsimp only [pB]; omega),
              hT.hgt_wEnd pB (by dsimp only [pB]; omega)]
            simp [extIsSym])
        rw [hdR] at hsc
        exact hsc.mono_band (by omega) (by dsimp only [pB, hi]; omega)
      set T2 := Function.update T1 pB (.inl .uOne)
      have hT2Eq : T2 = TSt (done + 1) := by
        funext i; dsimp only [T2, T1, TSt]
        by_cases h1i : i = pB
        · subst h1i
          rw [Function.update_self]
          have hmem := extPatch_mem
            (extPatch T (pD + 1) (List.replicate (done + 1) (.inl .uMark)))
            (wEnd + 1) (suf ++ List.replicate (done + 1) (.inl .uOne))
            (k := suf.length + done) (by simp)
          have hget : (suf ++ List.replicate (done + 1) (.inl .uOne))[suf.length + done]'(by simp) =
              .inl .uOne := by
            rw [List.getElem_append_right (by omega)]
            simp [List.getElem_replicate]
          rw [hget] at hmem
          simpa [pB] using hmem.symm
        · rw [Function.update_of_ne h1i]
          by_cases h2i : i = pD + 1 + (done : ℤ)
          · subst h2i
            rw [Function.update_self, extPatch_lt _ _ _ (by omega)]
            have hmem := extPatch_mem T (pD + 1) (List.replicate (done + 1) (.inl .uMark))
              (k := done) (by simp)
            simpa using hmem.symm
          · rw [Function.update_of_ne h2i]
            by_cases hltW : i < wEnd + 1
            · rw [extPatch_lt _ _ _ hltW, extPatch_lt _ _ _ hltW]
              by_cases hM : pD + 1 ≤ i ∧ i < pD + 1 + (done : ℤ)
              · set u := (i - (pD + 1)).toNat
                rw [show i = pD + 1 + (u : ℤ) by omega,
                  extPatch_mem _ _ _ (by simp; omega), extPatch_mem _ _ _ (by simp; omega)]
                simp
              · by_cases hltP : i < pD + 1
                · rw [extPatch_lt _ _ _ hltP, extPatch_lt _ _ _ hltP]
                · rw [extPatch_ge _ _ _ (by simp; omega), extPatch_ge _ _ _ (by simp; omega)]
            · by_cases hS : i < pB
              · set u := (i - (wEnd + 1)).toNat
                have hu1 : u < (suf ++ List.replicate done
                    (Sum.inl (β := K) (ExtSym.uOne (σ := σ) (subM := subM)))).length := by
                  simp only [List.length_append,
                    List.length_replicate]; dsimp only [pB] at hS; omega
                have hu2 : u < (suf ++ List.replicate (done + 1)
                    (Sum.inl (β := K) (ExtSym.uOne (σ := σ) (subM := subM)))).length := by
                  simp only [List.length_append,
                    List.length_replicate]; dsimp only [pB] at hS; omega
                rw [show i = wEnd + 1 + (u : ℤ) by omega, extPatch_mem _ _ _ hu1,
                  extPatch_mem _ _ _ hu2]
                by_cases hs : u < suf.length
                · rw [List.getElem_append_left hs, List.getElem_append_left hs]
                · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega),
                    List.getElem_replicate, List.getElem_replicate]
              · rw [extPatch_ge _ _ _ (by simp; dsimp only [pB] at h1i hS; omega),
                  extPatch_ge _ _ _ (by simp; dsimp only [pB] at h1i hS; omega),
                  extPatch_ge _ _ _ (by simp; omega), extPatch_ge _ _ _ (by simp; omega)]
      have h3 := (KTMProg.runs_writeSym (K := K) (bo := bo) (blank := .blank)
        (rDef (σ := σ) (subM := subM) (D := D)) .uOne .right regs T1 pB).mono_band
        (lo' := lo) (hi' := hi) (by dsimp only [pB]; simp; omega)
        (by dsimp only [pB, hi]; simp; omega)
      simp only [KTMShift.delta_right] at h3
      change (KTMProg.writeSym rDef .uOne .right).Runs regs T1 pB regs T2 (pB + -1) lo hi 1 at h3
      rw [hT2Eq] at h3
      set dL : ℕ := (pB - 1 - (pD + 1 + (done : ℤ))).toNat
      have hdL : pB - 1 - (dL : ℤ) = pD + 1 + (done : ℤ) := by dsimp only [dL, pB]; omega
      have h4 : (KTMProg.scanLeft (K := K) (bo := bo) (blank := .blank)
          (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .uMark)).Runs
          regs (TSt (done + 1)) (pB - 1) regs (TSt (done + 1)) (pD + 1 + (done : ℤ))
          lo hi (dL + 1) := by
        have hsc := KTMProg.runs_scanLeft (K := K) (bo := bo) (blank := .blank)
          (rDef (σ := σ) (subM := subM) (D :=
            D)) (extIsSym .uMark) regs (TSt (done + 1)) (pB - 1) dL
          (fun j hj => by
            set pos := pB - 1 - (j : ℤ)
            dsimp only [TSt]
            by_cases hleW : pos ≤ wEnd
            · rw [extPatch_lt _ _ _ (by omega), extPatch_ge _ _ _ (by
                simp; dsimp only [pos, dL, pB] at *; omega)]
              have hnm := hT.ne_uMark pos
              rcases hc : T pos with g | a
              · simp only [extIsSym, decide_eq_false_iff_not]; intro he; exact hnm (by rw [hc, he])
              · rfl
            · set u := (pos - (wEnd + 1)).toNat
              have hu : u < (suf ++ List.replicate (done + 1)
                  (Sum.inl (β := K) (ExtSym.uOne (σ := σ) (subM := subM)))).length := by
                simp only [List.length_append, List.length_replicate]; dsimp only [pos,
                  pB] at *; omega
              rw [show pos = wEnd + 1 + (u : ℤ) by omega, extPatch_mem _ _ _ hu]
              have hmem := List.getElem_mem hu
              have hnm : (suf ++ List.replicate (done + 1)
                  (Sum.inl (β := K) (ExtSym.uOne (σ := σ) (subM :=
                    subM))))[u]'hu ≠ .inl .uMark := by
                rcases List.mem_append.mp hmem with h | h
                · exact (hsuf _ h).2.1
                · rw [List.mem_replicate] at h; rw [h.2]; simp
              rcases hc : (suf ++ List.replicate (done + 1)
                  (Sum.inl (β := K) (ExtSym.uOne (σ := σ) (subM := subM))))[u]'hu with g | a
              · simp only [extIsSym, decide_eq_false_iff_not]; intro he; exact hnm (by rw [hc, he])
              · rfl)
          (by
            rw [hdL]; dsimp only [TSt]
            rw [extPatch_lt _ _ _ (by omega), extPatch_mem _ _ _ (by simp)]
            simp [extIsSym])
        rw [hdL] at hsc
        exact hsc.mono_band (by omega) (by dsimp only [pB, hi]; omega)
      have h5 := (KTMProg.runs_move (K := K) (bo := bo) (blank := .blank)
        (rDef (σ := σ) (subM := subM) (D := D)) .left regs (TSt (done + 1))
        (pD + 1 + (done : ℤ))).mono_band (lo' := lo) (hi' := hi) (by simp; omega)
        (by dsimp only [hi]; simp; omega)
      simp only [KTMShift.delta_left] at h5
      rw [show pB + -1 = pB - 1 by omega] at h3
      rw [show pD + 1 + (done : ℤ) + 1 = pD + 1 + ((done + 1 : ℕ) : ℤ) by omega] at h5
      obtain ⟨tRest, hRest⟩ := ih (done + 1) (by omega)
      have hBody := h1.seq (h2.seq (h3.seq (h4.seq h5)))
      have hStep := (KTMProg.runs_whileCell_step (K := K) (bo := bo) (blank := .blank)
        (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .uOne) _
        (by rw [hAtDone]; simp [extIsSym]) hBody hRest).mono_band (lo' := lo) (hi' := hi)
        (by simp; omega) (by dsimp only [hi]; simp; omega)
      exact ⟨_, hStep⟩
  obtain ⟨tCopy, hCopy⟩ := hCopyLoop v 0 (zero_add v)
  rw [hTSt0, Nat.cast_zero, add_zero] at hCopy
  -- Step 3: step left `-1` to `pD + v`, then restore `v` `.uMark` cells back to `.uOne`.
  have hStepL := (KTMProg.runs_move (K := K) (bo := bo) (blank := .blank)
    (rDef (σ := σ) (subM := subM) (D := D)) .right regs (TSt v) (pD + 1 + (v : ℤ))).mono_band
    (lo' := lo) (hi' := hi) (by simp; omega) (by dsimp only [hi]; simp; omega)
  simp only [KTMShift.delta_right, show pD + 1 + (v : ℤ) + -1 = pD + (v : ℤ) by omega] at hStepL
  let TRest : ℕ → (ℤ → ExtSym σ subM ⊕ K) := fun rem =>
    extPatch (extPatch T (pD + 1) (List.replicate rem (.inl .uMark)))
      (wEnd + 1) (suf ++ List.replicate v (.inl .uOne))
  have hRestoreLoop : ∀ rem : ℕ, rem ≤ v →
      ∃ t : ℕ, (KTMProg.whileCell (K := K) (bo := bo) (blank := .blank)
        (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .uMark)
        (KTMProg.writeSym rDef .uOne .right)).Runs
        regs (TRest rem) (pD + (rem : ℤ)) regs (TRest 0) pD lo hi t := by
    intro rem
    induction rem with
    | zero =>
      intro _
      have hNotM : TRest 0 pD ≠ .inl .uMark := by
        dsimp only [TRest]
        rw [extPatch_lt _ _ _ (by omega), extPatch_lt _ _ _ (by omega)]
        exact hpD_ne
      have hStop := (KTMProg.runs_whileCell_stop (K := K) (bo := bo) (blank := .blank)
        (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .uMark)
        (KTMProg.writeSym rDef .uOne .right) regs (TRest 0) pD (by
          rcases hc : TRest 0 pD with g | a
          · simp only [extIsSym, decide_eq_false_iff_not]; intro he; exact hNotM (by rw [hc, he])
          · rfl)).mono_band (lo' := lo) (hi' := hi) (by omega)
        (by dsimp only [hi]; omega)
      exact ⟨1, by simpa only [Nat.cast_zero, add_zero] using hStop⟩
    | succ rem ih =>
      intro hrv
      have hAtM : TRest (rem + 1) (pD + ((rem + 1 : ℕ) : ℤ)) = .inl .uMark := by
        dsimp only [TRest]
        rw [extPatch_lt _ _ _ (by omega),
          show pD + ((rem + 1 : ℕ) : ℤ) = pD + 1 + (rem : ℤ) by omega,
          extPatch_mem _ _ _ (by simp)]
        simp
      have hUpd : Function.update (TRest (rem + 1)) (pD + ((rem + 1 : ℕ) : ℤ)) (.inl .uOne) =
          TRest rem := by
        funext i; dsimp only [TRest]
        by_cases h1 : i = pD + ((rem + 1 : ℕ) : ℤ)
        · subst h1
          rw [Function.update_self, extPatch_lt _ _ _ (by omega),
            extPatch_ge _ _ _ (by simp; omega),
            show pD + ((rem + 1 : ℕ) : ℤ) = pD + 1 + (rem : ℤ) by omega, hSlotU rem (by omega)]
        · rw [Function.update_of_ne h1]
          by_cases hltW : i < wEnd + 1
          · rw [extPatch_lt _ _ _ hltW, extPatch_lt _ _ _ hltW]
            by_cases hM : pD + 1 ≤ i ∧ i < pD + 1 + (rem : ℤ)
            · rw [show i = pD + 1 + ((i - (pD + 1)).toNat : ℤ) by omega,
                extPatch_mem _ _ _ (by simp; omega), extPatch_mem _ _ _ (by simp; omega)]; simp
            · by_cases hltP : i < pD + 1
              · rw [extPatch_lt _ _ _ hltP, extPatch_lt _ _ _ hltP]
              · rw [extPatch_ge _ _ _ (by simp; omega), extPatch_ge _ _ _ (by simp; omega)]
          · by_cases hS : i < wEnd + 1 + ((suf ++ List.replicate v
                (Sum.inl (β := K) (ExtSym.uOne (σ := σ) (subM := subM)))).length : ℤ)
            · rw [show i = wEnd + 1 + ((i - (wEnd + 1)).toNat : ℤ) by omega,
                extPatch_mem _ _ _ (by omega), extPatch_mem _ _ _ (by omega)]
            · simp only [List.length_append, List.length_replicate] at hS
              rw [extPatch_ge _ _ _ (by simp; omega), extPatch_ge _ _ _ (by simp; omega),
                extPatch_ge _ _ _ (by simp; omega), extPatch_ge _ _ _ (by simp; omega)]
      have hW := (KTMProg.runs_writeSym (K := K) (bo := bo) (blank := .blank)
        (rDef (σ := σ) (subM := subM) (D := D)) .uOne .right regs (TRest (rem + 1))
        (pD + ((rem + 1 : ℕ) : ℤ))).mono_band (lo' := lo) (hi' := hi) (by simp; omega)
        (by dsimp only [hi]; simp; omega)
      simp only [KTMShift.delta_right, hUpd,
        show pD + ((rem + 1 : ℕ) : ℤ) + -1 = pD + (rem : ℤ) by omega] at hW
      obtain ⟨tR, hR⟩ := ih (by omega)
      exact ⟨_, (KTMProg.runs_whileCell_step (K := K) (bo := bo) (blank := .blank)
        (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .uMark) _
        (by rw [hAtM]; simp [extIsSym]) hW hR).mono_band (lo' := lo) (hi' := hi)
        (by simp; omega) (by dsimp only [hi]; simp; omega)⟩
  obtain ⟨tRest, hRest⟩ := hRestoreLoop v (le_refl _)
  have hTRest0 : TRest 0 = extPatch T (wEnd + 1) (suf ++ List.replicate v (.inl .uOne)) := by
    simp [TRest, extPatch_nil]
  rw [hTRest0] at hRest
  set TFin := extPatch T (wEnd + 1) (suf ++ List.replicate v (.inl .uOne))
  have hScanW : (KTMProg.scanRight (K := K) (bo := bo) (blank := .blank)
      (rDef (σ := σ) (subM := subM) (D := D)) (extIsSym .workEnd)).Runs
      regs TFin pD regs TFin wEnd lo hi ((wEnd - pD).toNat + 1) := by
    have hsc := (scanR_wEnd_runs (D := D) hT regs (h := pD) (by omega)).congr_tape (T₂ := TFin)
      (fun i _ hi2 => extPatch_lt T (wEnd + 1) _ (by omega))
    rw [show (fun i => if pD ≤ i ∧ i ≤ wEnd then T i else TFin i) = TFin from
      funext fun i => by
        split_ifs with hb
        · exact (extPatch_lt T (wEnd + 1) _ (by omega)).symm
        · rfl] at hsc
    exact hsc.mono_band (by omega) (by dsimp only [hi]; omega)
  exact ⟨_, hGo'.seq (hCopy.seq (hStepL.seq (hRest.seq hScanW)))⟩

end ExtTapePrimitives

end Papers.arxiv_2502_12939
