module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Micah D. Tillman, "How Prime Factors Form
   Fractals", arXiv:2502.15743 (v1), https://arxiv.org/abs/2502.15743. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Computability.Partrec
public import Mathlib.Data.Nat.PadicValNat
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.PNat.Basic
public import Mathlib.Data.PNat.Defs
public import Mathlib.Data.Set.Basic
public import Mathlib.Order.Monotone.Basic
import Mathlib.Computability.Primrec.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Fractal Sequences and the $p$-adic Valuation Sequence

This module formalizes Section 3 ("Fractal Sequences", lines 308–437 of
`primefactors.tex`) of Micah D. Tillman's paper *How Prime Factors Form Fractals*
(`arXiv:2502.15743v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `padicValSeq`, `padicValSet`: the 1-indexed $p$-adic valuation sequence $v_p\langle\rangle$
  and the $p$-adic valuation set $v_p\{\}$ of all sequences $v_p\langle\rangle$ for prime $p$
  (Definition 7).
- `IsProperSubseqIndex`, `IsSelfContaining`, `IsPredictablySelfContaining`,
  `repeatFiniteSeq`, `IsAperiodicSeq`, `IsFractalSeq`: 1-indexed sequence properties
  characterizing proper subsequences, self-containment, computably predictable self-containment,
  periodic concatenation repetition, aperiodicity, and fractal sequences
  (Definitions 8, 9, 10, 11).
- `decimationIndex`, `decimationIndex_computable`, `decimationIndex_isProperSubseqIndex`,
  `padicValSeq_decimationIndex`: the three-step decimation rule skipping $p$ terms and selecting
  every $(p + 1)$-th term (Section 3.2.1), its computability, proper-subsequence property, and
  invariance on $v_p\langle\rangle$.
- `padicValSeq_isPredictablySelfContaining`: every $v_p\langle\rangle$ for prime $p$ is
  predictably self-containing (Lemma 12).
- `padicValSeq_isAperiodic`: every $v_p\langle\rangle$ for prime $p$ is aperiodic (Lemma 13).
- `padicValSet_isFractal`, `padicValSeq_isFractal`: every sequence in $v_p\{\}$ (i.e.,
  $v_p\langle\rangle$ for every prime $p$) is a fractal sequence (Theorem 14).

## Source correspondence

- `arXiv:2502.15743v1`, Section 3 (`primefactors.tex`, lines 308–437):
  - Definition 7 (`primefactors.tex:312–319`) $\mapsto$ `padicValSeq`, `padicValSet`
  - Definition 8 (`primefactors.tex:329–331`) $\mapsto$ `IsFractalSeq`
  - Definition 9 (`primefactors.tex:335–338`) $\mapsto$ `IsSelfContaining`
  - Definition 10 (`primefactors.tex:344–346`) $\mapsto$ `IsPredictablySelfContaining`
  - Definition 11 (`primefactors.tex:352–354`) $\mapsto$ `repeatFiniteSeq`, `IsAperiodicSeq`
  - Three-step decimation rule (`primefactors.tex:371–379`) $\mapsto$ `decimationIndex`,
    `decimationIndex_computable`
  - Lemma 12 (`primefactors.tex:405–407`) $\mapsto$ `padicValSeq_isPredictablySelfContaining`
  - Lemma 13 (`primefactors.tex:417–419`) $\mapsto$ `padicValSeq_isAperiodic`
  - Theorem 14 (`primefactors.tex:425–427`) $\mapsto$ `padicValSet_isFractal`,
    `padicValSeq_isFractal`
-/

public section

namespace Papers.arxiv_2502_15743

/-! ### Definition 7: The $p$-adic valuation sequence and set -/

/-- The 1-indexed $p$-adic valuation sequence $v_p\langle\rangle$, whose $n$-th term
($n \in \mathbb{N}_+$) is `padicValNat p n`, the largest integer $k$ such that $p^k \mid n$. -/
@[expose] def padicValSeq (p : ℕ) : ℕ+ → ℕ := fun n ↦ padicValNat p (n : ℕ)

/-- Unapplied unfolding lemma for `padicValSeq`. -/
theorem padicValSeq_def (p : ℕ) : padicValSeq p = fun n : ℕ+ ↦ padicValNat p (n : ℕ) := rfl

/-- Evaluation of `padicValSeq p` at `n : ℕ+`. -/
@[simp]
theorem padicValSeq_apply (p : ℕ) (n : ℕ+) : padicValSeq p n = padicValNat p (n : ℕ) := rfl

/-- The $p$-adic valuation set $v_p\{\}$ (**Definition 7**), the set of all $p$-adic valuation
sequences $v_p\langle\rangle$ for prime $p$. -/
def padicValSet : Set (ℕ+ → ℕ) :=
  {a | ∃ p : ℕ, p.Prime ∧ a = padicValSeq p}

/-- Unapplied unfolding lemma for `padicValSet`. -/
theorem padicValSet_def :
    padicValSet = {a | ∃ p : ℕ, p.Prime ∧ a = padicValSeq p} := by rfl

/-- Membership characterization for `padicValSet`. -/
@[simp]
theorem mem_padicValSet_iff (a : ℕ+ → ℕ) :
    a ∈ padicValSet ↔ ∃ p : ℕ, p.Prime ∧ a = padicValSeq p :=
  Iff.rfl

/-- Every prime `p` yields a sequence `padicValSeq p` in `padicValSet`. -/
theorem padicValSeq_mem_padicValSet {p : ℕ} (hp : p.Prime) :
    padicValSeq p ∈ padicValSet :=
  ⟨p, hp, rfl⟩

/-- At index `1`, every $p$-adic valuation sequence equals `0`. -/
theorem padicValSeq_one (p : ℕ) : padicValSeq p 1 = 0 := by
  simp [padicValSeq_apply, Nat.padicValNat_def]

/-- For prime `p`, the $p$-adic valuation sequence evaluates to `k` at `p ^ k`. -/
theorem padicValSeq_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    padicValSeq p (Nat.toPNat (p ^ k) (Nat.pow_pos hp.pos)) = k := by
  rw [padicValSeq_apply, Nat.padicValNat_def]
  exact multiplicity_base_pow hp.one_lt k

/-- For prime `p`, the $p$-adic valuation sequence evaluates to `1` at `p`. -/
theorem padicValSeq_prime_self {p : ℕ} (hp : p.Prime) :
    padicValSeq p (Nat.toPNat p hp.pos) = 1 := by
  simpa using padicValSeq_prime_pow hp 1

/-! ### Definitions 8, 9, 10, 11: Self-containment, aperiodicity, and fractal sequences -/

/-- A strictly increasing index map `φ : ℕ+ → ℕ+` defines a proper subsequence when `φ ≠ id`. -/
def IsProperSubseqIndex (φ : ℕ+ → ℕ+) : Prop := StrictMono φ ∧ φ ≠ id

/-- Unfolding characterization of `IsProperSubseqIndex`. -/
theorem isProperSubseqIndex_iff (φ : ℕ+ → ℕ+) :
    IsProperSubseqIndex φ ↔ StrictMono φ ∧ φ ≠ id := Iff.rfl

private theorem strictMono_pnat_le {φ : ℕ+ → ℕ+} (hmono : StrictMono φ) (i : ℕ+) : i ≤ φ i := by
  rcases i with ⟨n, hn⟩
  induction n, hn using Nat.le_induction with
  | base => exact (φ 1).pos
  | succ k hk ih =>
    have hlt : φ ⟨k, hk⟩ < φ ⟨k + 1, Nat.succ_pos k⟩ :=
      hmono (PNat.mk_lt_mk k (k + 1) hk (Nat.succ_pos k) |>.mpr (Nat.lt_succ_self k))
    exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt ih hlt)

/-- A strictly increasing index map `φ : ℕ+ → ℕ+` defines a proper subsequence if and only if
`i < φ i` for at least one `i : ℕ+`. -/
theorem isProperSubseqIndex_iff_exists_lt (φ : ℕ+ → ℕ+) :
    IsProperSubseqIndex φ ↔ StrictMono φ ∧ ∃ i : ℕ+, i < φ i := by
  constructor
  · rintro ⟨hmono, hne⟩
    refine ⟨hmono, ?_⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    exact ⟨i, lt_of_le_of_ne (strictMono_pnat_le hmono i) (Ne.symm hi)⟩
  · rintro ⟨hmono, i, hi⟩
    refine ⟨hmono, fun h ↦ ?_⟩
    rw [h, id_eq] at hi
    exact lt_irrefl i hi

/-- A 1-indexed sequence `a : ℕ+ → α` is self-containing (**Definition 9**) if it admits a
proper subsequence index map `φ : ℕ+ → ℕ+` such that `a (φ i) = a i` for all `i : ℕ+`. -/
def IsSelfContaining {α : Type*} (a : ℕ+ → α) : Prop :=
  ∃ φ : ℕ+ → ℕ+, IsProperSubseqIndex φ ∧ ∀ i : ℕ+, a (φ i) = a i

/-- Unfolding characterization of `IsSelfContaining`. -/
theorem isSelfContaining_iff {α : Type*} (a : ℕ+ → α) :
    IsSelfContaining a ↔ ∃ φ : ℕ+ → ℕ+, IsProperSubseqIndex φ ∧ ∀ i : ℕ+, a (φ i) = a i :=
  Iff.rfl

/-- A 1-indexed sequence `a : ℕ+ → α` is predictably self-containing (**Definition 10**) if
there exists a computable index selection rule `φ : ℕ+ → ℕ+` (determining the `i`-th selected
index algorithmically from `i` without requiring knowledge of `a i`) witnessing self-containment
of `a`. -/
def IsPredictablySelfContaining {α : Type*} (a : ℕ+ → α) : Prop :=
  ∃ φ : ℕ+ → ℕ+,
    Computable (fun n : ℕ ↦ (φ (Nat.succPNat n) : ℕ)) ∧
      IsProperSubseqIndex φ ∧ ∀ i : ℕ+, a (φ i) = a i

/-- Unfolding characterization of `IsPredictablySelfContaining`. -/
theorem isPredictablySelfContaining_iff {α : Type*} (a : ℕ+ → α) :
    IsPredictablySelfContaining a ↔
      ∃ φ : ℕ+ → ℕ+,
        Computable (fun n : ℕ ↦ (φ (Nat.succPNat n) : ℕ)) ∧
          IsProperSubseqIndex φ ∧ ∀ i : ℕ+, a (φ i) = a i :=
  Iff.rfl

/-- Every predictably self-containing sequence is self-containing. -/
theorem IsPredictablySelfContaining.isSelfContaining {α : Type*} {a : ℕ+ → α}
    (h : IsPredictablySelfContaining a) : IsSelfContaining a :=
  let ⟨φ, _, hsub, heq⟩ := h
  ⟨φ, hsub, heq⟩

/-- Infinite periodic concatenation `b + b + b + ⋯` of a nonempty finite sequence `b : List α`,
indexed by `ℕ+` via `(i - 1) mod b.length`. -/
@[expose] def repeatFiniteSeq {α : Type*} (b : List α) (hb : b ≠ []) : ℕ+ → α :=
  fun i ↦ b[((i : ℕ) - 1) % b.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hb))

/-- Evaluation of `repeatFiniteSeq b hb` at `i : ℕ+`. -/
@[simp]
theorem repeatFiniteSeq_apply {α : Type*} (b : List α) (hb : b ≠ []) (i : ℕ+) :
    repeatFiniteSeq b hb i =
      b[((i : ℕ) - 1) % b.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hb)) :=
  rfl

/-- A 1-indexed sequence `a : ℕ+ → α` is aperiodic (**Definition 11**) if it cannot be
expressed as the infinite periodic concatenation `b + b + b + ⋯` of any nonempty finite
block `b`. -/
def IsAperiodicSeq {α : Type*} (a : ℕ+ → α) : Prop :=
  ¬ ∃ (b : List α) (hb : b ≠ []), a = repeatFiniteSeq b hb

/-- Unfolding characterization of `IsAperiodicSeq`. -/
theorem isAperiodicSeq_iff {α : Type*} (a : ℕ+ → α) :
    IsAperiodicSeq a ↔ ¬ ∃ (b : List α) (hb : b ≠ []), a = repeatFiniteSeq b hb :=
  Iff.rfl

/-- Shifting by `b.length` preserves `repeatFiniteSeq b hb`. -/
theorem repeatFiniteSeq_shift {α : Type*} (b : List α) (hb : b ≠ []) (i : ℕ+) :
    repeatFiniteSeq b hb (Nat.toPNat ((i : ℕ) + b.length) (Nat.add_pos_left i.pos _)) =
      repeatFiniteSeq b hb i := by
  simp only [repeatFiniteSeq_apply]
  congr 1
  have hi : 1 ≤ (i : ℕ) := i.pos
  have hsub : (i : ℕ) + b.length - 1 = (i : ℕ) - 1 + b.length := by omega
  simp only [Nat.toPNat, PNat.mk_coe]
  rw [hsub, Nat.add_mod_right]

/-- A 1-indexed sequence is aperiodic if and only if it admits no positive period `q > 0`. -/
theorem isAperiodicSeq_iff_no_period {α : Type*} (a : ℕ+ → α) :
    IsAperiodicSeq a ↔
      ¬ ∃ q : ℕ, 0 < q ∧
        ∀ i : ℕ+, a (Nat.toPNat ((i : ℕ) + q) (Nat.add_pos_left i.pos _)) = a i := by
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨b, hb, rfl⟩
    exact ⟨b.length, List.length_pos_of_ne_nil hb, repeatFiniteSeq_shift b hb⟩
  · rintro ⟨q, hq, hper⟩
    let b : List α := List.ofFn (fun k : Fin q ↦ a (Nat.succPNat k.1))
    have hb : b ≠ [] := by
      intro hnil
      have hlen : b.length = 0 := congrArg List.length hnil
      simp [b] at hlen
      omega
    refine ⟨b, hb, funext fun i ↦ ?_⟩
    have hshift : ∀ (t : ℕ) (r : ℕ+),
        a (Nat.toPNat ((r : ℕ) + q * t) (Nat.add_pos_left r.pos _)) = a r := by
      intro t
      induction t with
      | zero =>
        intro r
        have h0 : Nat.toPNat ((r : ℕ) + q * 0) (Nat.add_pos_left r.pos _) = r :=
          PNat.eq (by simp [Nat.toPNat])
        rw [h0]
      | succ t ih =>
        intro r
        let r' : ℕ+ := Nat.toPNat ((r : ℕ) + q * t) (Nat.add_pos_left r.pos _)
        have hstep : Nat.toPNat ((r : ℕ) + q * (t + 1)) (Nat.add_pos_left r.pos _) =
            Nat.toPNat ((r' : ℕ) + q) (Nat.add_pos_left r'.pos _) := by
          apply PNat.eq
          change (r : ℕ) + q * (t + 1) = ((r : ℕ) + q * t) + q
          rw [Nat.mul_add, Nat.mul_one]
          omega
        rw [hstep, hper r', ih r]
    have hblen : b.length = q := by simp [b]
    have hmod : ((i : ℕ) - 1) % b.length < q := by
      rw [hblen]
      exact Nat.mod_lt _ hq
    simp only [repeatFiniteSeq_apply, b, List.getElem_ofFn]
    have hi : 1 ≤ (i : ℕ) := i.pos
    have hdecomp : q * (((i : ℕ) - 1) / q) + ((i : ℕ) - 1) % q = (i : ℕ) - 1 :=
      Nat.div_add_mod ((i : ℕ) - 1) q
    let base : ℕ+ := Nat.succPNat (((i : ℕ) - 1) % q)
    have hbase : Nat.succPNat (((i : ℕ) - 1) % b.length) = base := by
      apply PNat.eq
      simp [base, hblen]
    have hid : i = Nat.toPNat ((base : ℕ) + q * (((i : ℕ) - 1) / q))
        (Nat.add_pos_left base.pos _) := by
      apply PNat.eq
      change (i : ℕ) = (((i : ℕ) - 1) % q + 1) + q * (((i : ℕ) - 1) / q)
      omega
    rw [hbase]
    conv_lhs => rw [hid]
    exact hshift (((i : ℕ) - 1) / q) base

/-- A 1-indexed sequence is fractal (**Definition 8**) if it is both predictably
self-containing and aperiodic. -/
def IsFractalSeq {α : Type*} (a : ℕ+ → α) : Prop :=
  IsPredictablySelfContaining a ∧ IsAperiodicSeq a

/-- Unfolding characterization of `IsFractalSeq`. -/
theorem isFractalSeq_iff {α : Type*} (a : ℕ+ → α) :
    IsFractalSeq a ↔ IsPredictablySelfContaining a ∧ IsAperiodicSeq a := Iff.rfl

/-! ### The three-step decimation rule and Lemmas 12–13, Theorem 14 -/

/-- The three-step decimation index map for parameter `p` (Section 3.2.1): repeatedly skipping
`p` terms and selecting the `(p + 1)`-th term sends `f : ℕ+` to `(p + 1) * f`. -/
@[expose] def decimationIndex (p : ℕ) (f : ℕ+) : ℕ+ :=
  Nat.toPNat ((p + 1) * (f : ℕ)) (Nat.mul_pos (Nat.succ_pos p) f.pos)

/-- Underlying natural number of `decimationIndex p f`. -/
@[simp]
theorem decimationIndex_coe (p : ℕ) (f : ℕ+) :
    ((decimationIndex p f : ℕ+) : ℕ) = (p + 1) * (f : ℕ) := rfl

/-- For `1 ≤ p`, `decimationIndex p` is a proper subsequence index map. -/
theorem decimationIndex_isProperSubseqIndex {p : ℕ} (hp : 1 ≤ p) :
    IsProperSubseqIndex (decimationIndex p) := by
  refine ⟨fun f₁ f₂ hlt ↦ ?_, fun heq ↦ ?_⟩
  · exact (PNat.coe_lt_coe (decimationIndex p f₁) (decimationIndex p f₂)).mp
      (Nat.mul_lt_mul_of_pos_left hlt (Nat.succ_pos p))
  · have h1 := congrArg (fun g : ℕ+ → ℕ+ ↦ ((g 1 : ℕ+) : ℕ)) heq
    simp only [decimationIndex_coe, PNat.val_ofNat, Nat.mul_one, id_eq] at h1
    omega

/-- The three-step decimation index map `decimationIndex p` is computable (`n ↦ (p + 1) * (n + 1)`
under `Nat.succPNat`). -/
theorem decimationIndex_computable (p : ℕ) :
    Computable (fun n : ℕ ↦ (decimationIndex p (Nat.succPNat n) : ℕ)) :=
  ((Primrec₂.unpaired'.mp Nat.Primrec.mul).comp (Primrec.const (p + 1)) Primrec.succ).to_comp

private theorem not_dvd_succ_of_prime {p : ℕ} (hp : p.Prime) : ¬ p ∣ p + 1 := by
  intro hdvd
  have h1 : p ∣ 1 := (Nat.dvd_add_right (dvd_refl p)).mp hdvd
  exact hp.not_dvd_one h1

/-- For prime `p`, evaluating `padicValSeq p` along `decimationIndex p` leaves every term
invariant: $v_p((p + 1) f) = v_p(f)$. -/
theorem padicValSeq_decimationIndex {p : ℕ} (hp : p.Prime) (f : ℕ+) :
    padicValSeq p (decimationIndex p f) = padicValSeq p f := by
  have : Fact p.Prime := ⟨hp⟩
  rw [padicValSeq_apply, padicValSeq_apply, decimationIndex_coe,
    Nat.padicValNat_def, Nat.padicValNat_def,
    Nat.multiplicity_mul (Nat.add_one_ne_zero p) f.ne_zero,
    multiplicity_eq_zero_of_not_dvd (not_dvd_succ_of_prime hp), Nat.zero_add]

/-- **Lemma 12** (`primefactors.tex`, lines 405–407): For every prime `p`, the $p$-adic
valuation sequence $v_p\langle\rangle$ is predictably self-containing. -/
theorem padicValSeq_isPredictablySelfContaining {p : ℕ} (hp : p.Prime) :
    IsPredictablySelfContaining (padicValSeq p) :=
  ⟨decimationIndex p, decimationIndex_computable p,
    decimationIndex_isProperSubseqIndex hp.one_le, padicValSeq_decimationIndex hp⟩

/-- **Lemma 13** (`primefactors.tex`, lines 417–419): For every prime `p`, the $p$-adic
valuation sequence $v_p\langle\rangle$ is aperiodic. -/
theorem padicValSeq_isAperiodic {p : ℕ} (hp : p.Prime) :
    IsAperiodicSeq (padicValSeq p) := by
  rw [isAperiodicSeq_iff_no_period]
  rintro ⟨q, hq, hper⟩
  have hshift : ∀ (t : ℕ) (r : ℕ+),
      padicValSeq p (Nat.toPNat ((r : ℕ) + q * t) (Nat.add_pos_left r.pos _)) =
        padicValSeq p r := by
    intro t
    induction t with
    | zero =>
      intro r
      have h0 : Nat.toPNat ((r : ℕ) + q * 0) (Nat.add_pos_left r.pos _) = r :=
        PNat.eq (by simp [Nat.toPNat])
      rw [h0]
    | succ t ih =>
      intro r
      let r' : ℕ+ := Nat.toPNat ((r : ℕ) + q * t) (Nat.add_pos_left r.pos _)
      have hstep : Nat.toPNat ((r : ℕ) + q * (t + 1)) (Nat.add_pos_left r.pos _) =
          Nat.toPNat ((r' : ℕ) + q) (Nat.add_pos_left r'.pos _) := by
        apply PNat.eq
        change (r : ℕ) + q * (t + 1) = ((r : ℕ) + q * t) + q
        rw [Nat.mul_add, Nat.mul_one]
        omega
      rw [hstep, hper r', ih r]
  have hpow_pos : 0 < p ^ q := Nat.pow_pos hp.pos
  let m : ℕ := (p ^ q - 1) % q
  let t : ℕ := (p ^ q - 1) / q
  let base : ℕ+ := Nat.succPNat m
  have hdecomp : q * t + m = p ^ q - 1 := Nat.div_add_mod (p ^ q - 1) q
  have hid : Nat.toPNat (p ^ q) hpow_pos =
      Nat.toPNat ((base : ℕ) + q * t) (Nat.add_pos_left base.pos _) := by
    apply PNat.eq
    change p ^ q = (m + 1) + q * t
    omega
  have hval_eq : padicValSeq p (Nat.toPNat (p ^ q) hpow_pos) = padicValSeq p base := by
    rw [hid, hshift]
  rw [padicValSeq_prime_pow hp q, padicValSeq_apply, Nat.padicValNat_def] at hval_eq
  have hlt_succ : multiplicity p (base : ℕ) < (base : ℕ) :=
    Nat.multiplicity_lt_self base.ne_zero
  have hbase_coe : (base : ℕ) = m + 1 := rfl
  have hm_lt : m < q := Nat.mod_lt _ hq
  omega

/-- **Theorem 14** (`primefactors.tex`, lines 425–427): For every prime `p`, the $p$-adic
valuation sequence $v_p\langle\rangle$ is a fractal sequence. -/
theorem padicValSeq_isFractal {p : ℕ} (hp : p.Prime) :
    IsFractalSeq (padicValSeq p) :=
  ⟨padicValSeq_isPredictablySelfContaining hp, padicValSeq_isAperiodic hp⟩

/-- **Theorem 14** (`primefactors.tex`, lines 425–427): Every sequence in the $p$-adic valuation
set $v_p\{\}$ is a fractal sequence. -/
theorem padicValSet_isFractal : ∀ a ∈ padicValSet, IsFractalSeq a := by
  rintro a ⟨p, hp, rfl⟩
  exact padicValSeq_isFractal hp

end Papers.arxiv_2502_15743
