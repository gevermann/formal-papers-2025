module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Larrauri, "Ineffectiveness for
   Search and Undecidability of PCSP Meta-Problems", arXiv:2504.04639,
   https://arxiv.org/abs/2504.04639. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_04639.Reductions
public import Papers.arxiv_2504_04639.SourcesBase
public import Papers.arxiv_2504_04639.SourcesTriangles
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Factors

/-!
# Ordered-Partition Minions and Interpretations for Cyclic Polymorphisms

This module formalizes the minion constructions, characterizations, and interpretations from
Section 6.5 of Larrauri (`arXiv:2504.04639`, `main.tex:2476-2617, 2810-2828`):

- The ordered-partition minions `C_p` (`cyclicRawMinion`), cyclic-shift quotients `overline{C}_p`
  (`cyclicMinion`), and disjoint union `overline{C} = ⨆_{p prime} overline{C}_p`
  (`allCyclicMinion`).
- **Lemma `le:cyclic`** (`hasMinionHom_cyclicMinion_iff`), **Corollary `le:minion_all_cyclic`**
  (`hasMinionHom_allCyclicMinion_iff`), and `exists_cyclic_ge_two_iff_prime`.
- The finite rank-`3` description `cyclicDesc`, grid interpretation `cyclicGridInterp`,
  triangular-slice interpretation `cyclicTriInterp`, finite-sum helpers `sum_fin_pnat2`,
  `sum_fin_pnat3`, `sum_fin_pnat4`, `sum_fin_pnat5`, and Claim 1
  (`cyclicTriInterp_summand_homEquiv`, `cyclicGridInterp_finitelyEquivalent`).
-/

public section

namespace Papers.arxiv_2504_04639

section CyclicMinions

/-! ### Ordered-Partition Minions `C_p`, `overline{C}_p`, and `overline{C}` -/

/-- Index type of prime numbers `p`. -/
abbrev PrimeIdx : Type := { p : ℕ // Nat.Prime p }

/-- Positive arity associated to a prime index. -/
@[expose] def PrimeIdx.pnat (q : PrimeIdx) : ℕ+ := ⟨q.val, q.prop.pos⟩

/-- An `n`-ary ordered partition of `ZMod p` (`main.tex:2479-2485`). -/
@[ext] structure CyclicPart (p : ℕ) [NeZero p] (n : ℕ+) where
  /-- The `i`-th block of the ordered partition. -/
  part : Fin n → Finset (ZMod p)
  /-- The blocks cover all of `ZMod p`. -/
  cover : ∀ z : ZMod p, ∃ i : Fin n, z ∈ part i
  /-- Distinct blocks are pairwise disjoint. -/
  disjoint : ∀ i j : Fin n, i ≠ j → Disjoint (part i) (part j)

/-- Ordered partition induced by a labeling `f : ZMod p → Fin n`. -/
def CyclicPart.ofFun {p : ℕ} [NeZero p] {n : ℕ+} (f : ZMod p → Fin n) : CyclicPart p n where
  part i := Finset.univ.filter (fun z => f z = i)
  cover z := ⟨f z, by simp⟩
  disjoint i j hij := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz1 hz2
    exact hij (hz1.symm.trans hz2)

/-- The unique block index containing `z : ZMod p`. -/
noncomputable def CyclicPart.indexOf {p : ℕ} [NeZero p] {n : ℕ+}
    (ω : CyclicPart p n) (z : ZMod p) : Fin n :=
  Classical.choose (ω.cover z)

/-- Membership in `ω.part i` is equivalent to `ω.indexOf z = i`. -/
theorem CyclicPart.mem_part_iff {p : ℕ} [NeZero p] {n : ℕ+}
    (ω : CyclicPart p n) (z : ZMod p) (i : Fin n) :
    z ∈ ω.part i ↔ ω.indexOf z = i := by
  have hmem : z ∈ ω.part (ω.indexOf z) := Classical.choose_spec (ω.cover z)
  constructor
  · intro hz
    by_contra hne
    exact Finset.disjoint_left.mp (ω.disjoint _ _ hne) hmem hz
  · rintro rfl; exact hmem

/-- `CyclicPart.ofFun` inverts `indexOf`. -/
theorem CyclicPart.ofFun_indexOf {p : ℕ} [NeZero p] {n : ℕ+} (ω : CyclicPart p n) :
    CyclicPart.ofFun ω.indexOf = ω := by
  ext i z
  simp [CyclicPart.ofFun, ω.mem_part_iff]

/-- `indexOf` inverts `CyclicPart.ofFun`. -/
theorem CyclicPart.indexOf_ofFun {p : ℕ} [NeZero p] {n : ℕ+} (f : ZMod p → Fin n) (z : ZMod p) :
    (CyclicPart.ofFun f).indexOf z = f z := by
  rw [← (CyclicPart.ofFun f).mem_part_iff]
  simp [CyclicPart.ofFun]

/-- Sum of block cardinalities of an ordered partition of `ZMod p` equals `p`. -/
theorem CyclicPart.sum_card {p : ℕ} [NeZero p] {n : ℕ+} (ω : CyclicPart p n) :
    ∑ i : Fin n, (ω.part i).card = p := by
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin n))) ω.part :=
    fun i _ j _ hij => ω.disjoint i j hij
  have hbi : Finset.univ.biUnion ω.part = Finset.univ := by
    ext z; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]; exact ω.cover z
  rw [← Finset.card_biUnion hdisj, hbi, Finset.card_univ, ZMod.card]

/-- Minoring on ordered partitions: `(ω^π)(j) = ⋃_{i ∈ π⁻¹(j)} ω(i)` (`main.tex:2486-2487`). -/
def CyclicPart.minor {p : ℕ} [NeZero p] {n m : ℕ+}
    (ω : CyclicPart p n) (π : Fin n → Fin m) : CyclicPart p m where
  part j := (Finset.univ.filter (fun i : Fin n => π i = j)).biUnion ω.part
  cover z := by
    obtain ⟨i, hi⟩ := ω.cover z
    exact ⟨π i, Finset.mem_biUnion.mpr ⟨i, by simp, hi⟩⟩
  disjoint j₁ j₂ hne := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    obtain ⟨i₁, hi₁, hzi₁⟩ := Finset.mem_biUnion.mp hz1
    obtain ⟨i₂, hi₂, hzi₂⟩ := Finset.mem_biUnion.mp hz2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
    have heq : i₁ = i₂ := by
      by_contra hne'
      exact Finset.disjoint_left.mp (ω.disjoint _ _ hne') hzi₁ hzi₂
    exact hne (hi₁.symm.trans (heq ▸ hi₂))

/-- Minoring composes directly with `indexOf`. -/
theorem CyclicPart.indexOf_minor {p : ℕ} [NeZero p] {n m : ℕ+}
    (ω : CyclicPart p n) (π : Fin n → Fin m) (z : ZMod p) :
    (ω.minor π).indexOf z = π (ω.indexOf z) := by
  rw [← (ω.minor π).mem_part_iff]
  exact Finset.mem_biUnion.mpr ⟨ω.indexOf z, by simp, (ω.mem_part_iff z _).mpr rfl⟩

/-- Minoring acts by composition on `CyclicPart.ofFun`. -/
theorem CyclicPart.ofFun_minor {p : ℕ} [NeZero p] {n m : ℕ+}
    (f : ZMod p → Fin n) (π : Fin n → Fin m) :
    (CyclicPart.ofFun f).minor π = CyclicPart.ofFun (π ∘ f) := by
  rw [← (CyclicPart.ofFun (π ∘ f)).ofFun_indexOf, ← ((CyclicPart.ofFun f).minor π).ofFun_indexOf]
  congr 1; funext z
  simp [CyclicPart.indexOf_minor, CyclicPart.indexOf_ofFun]

/-- Card of a minored block is the sum of cards of preimage blocks. -/
theorem CyclicPart.card_minor {p : ℕ} [NeZero p] {n m : ℕ+}
    (ω : CyclicPart p n) (π : Fin n → Fin m) (j : Fin m) :
    ((ω.minor π).part j).card =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => π i = j), (ω.part i).card :=
  Finset.card_biUnion fun i₁ _ i₂ _ hne => ω.disjoint i₁ i₂ hne

/-- The auxiliary ordered-partition minion `C_p` (`main.tex:2476-2487`). -/
@[expose] def cyclicRawMinion (p : ℕ) [NeZero p] : Minion where
  Elem n := CyclicPart p n
  minor ω π := ω.minor π
  minor_id ω := by
    rw [← ω.ofFun_indexOf, CyclicPart.ofFun_minor]; rfl
  minor_comp ω π₁ π₂ := by
    rw [← ω.ofFun_indexOf, CyclicPart.ofFun_minor, CyclicPart.ofFun_minor, CyclicPart.ofFun_minor]
    rfl

/-- Translation equivalence `γ ~_p ω` on `C_p(n)` (`main.tex:2491-2493`). -/
@[expose] def CyclicShiftEquiv {p : ℕ} [NeZero p] {n : ℕ+}
    (γ ω : CyclicPart p n) : Prop :=
  ∃ m : ZMod p, ∀ i : Fin n, γ.part i = (ω.part i).image (· + m)

/-- `CyclicShiftEquiv` in terms of `indexOf`. -/
theorem cyclicShiftEquiv_iff_indexOf {p : ℕ} [NeZero p] {n : ℕ+}
    {γ ω : CyclicPart p n} :
    CyclicShiftEquiv γ ω ↔ ∃ m : ZMod p, ∀ z : ZMod p, γ.indexOf (z + m) = ω.indexOf z := by
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, fun z => ?_⟩
    rw [← γ.mem_part_iff, hm]
    exact Finset.mem_image.mpr ⟨z, (ω.mem_part_iff z _).mpr rfl, rfl⟩
  · rintro ⟨m, hm⟩
    refine ⟨m, fun i => ?_⟩
    ext y
    simp only [Finset.mem_image, γ.mem_part_iff, ω.mem_part_iff]
    constructor
    · intro hy
      refine ⟨y - m, ?_, sub_add_cancel y m⟩
      rw [← hm (y - m), sub_add_cancel]; exact hy
    · rintro ⟨z, hz, rfl⟩; rw [hm]; exact hz

/-- `CyclicShiftEquiv` preserves all block cardinalities. -/
theorem CyclicShiftEquiv.card_eq {p : ℕ} [NeZero p] {n : ℕ+}
    {γ ω : CyclicPart p n} (h : CyclicShiftEquiv γ ω) (i : Fin n) :
    (γ.part i).card = (ω.part i).card := by
  obtain ⟨m, hm⟩ := h
  rw [hm i]
  exact Finset.card_image_of_injective _ (add_left_injective m)

/-- Setoid induced by `CyclicShiftEquiv` on `C_p(n)`. -/
@[expose] def cyclicShiftSetoid (p : ℕ) [NeZero p] (n : ℕ+) : Setoid (CyclicPart p n) where
  r := CyclicShiftEquiv
  iseqv :=
    { refl := fun ω => cyclicShiftEquiv_iff_indexOf.mpr ⟨0, fun z => by simp⟩
      symm := fun h => by
        obtain ⟨m, hm⟩ := cyclicShiftEquiv_iff_indexOf.mp h
        exact cyclicShiftEquiv_iff_indexOf.mpr ⟨-m, fun z => by
          have := hm (z + -m); rw [neg_add_cancel_right] at this; exact this.symm⟩
      trans := fun h1 h2 => by
        obtain ⟨m1, hm1⟩ := cyclicShiftEquiv_iff_indexOf.mp h1
        obtain ⟨m2, hm2⟩ := cyclicShiftEquiv_iff_indexOf.mp h2
        exact cyclicShiftEquiv_iff_indexOf.mpr ⟨m2 + m1, fun z => by
          rw [← add_assoc, hm1, hm2]⟩ }

/-- Compatibility of `CyclicShiftEquiv` with minoring. -/
theorem CyclicShiftEquiv.minor {p : ℕ} [NeZero p] {n m : ℕ+}
    {γ ω : CyclicPart p n} (h : CyclicShiftEquiv γ ω) (π : Fin n → Fin m) :
    CyclicShiftEquiv (γ.minor π) (ω.minor π) := by
  obtain ⟨k, hk⟩ := cyclicShiftEquiv_iff_indexOf.mp h
  exact cyclicShiftEquiv_iff_indexOf.mpr ⟨k, fun z => by
    simp only [CyclicPart.indexOf_minor, hk]⟩

/-- The quotient minion `overline{C}_p = C_p / ~_p` (`main.tex:2493-2494`). -/
@[expose] def cyclicMinion (p : ℕ) [NeZero p] : Minion where
  Elem n := Quotient (cyclicShiftSetoid p n)
  minor q π := Quotient.liftOn q (fun ω => Quotient.mk _ (ω.minor π))
    (fun _ _ h => Quotient.sound (h.minor π))
  minor_id q := Quotient.inductionOn q fun ω => congrArg (Quotient.mk _)
    ((cyclicRawMinion p).minor_id ω)
  minor_comp q π₁ π₂ := Quotient.inductionOn q fun ω => congrArg (Quotient.mk _)
    ((cyclicRawMinion p).minor_comp ω π₁ π₂)

/-- Canonical `p`-ary generator `({0}, {1}, ..., {p-1})` of `C_p(p)`. -/
def cyclicGen (p : ℕ) [NeZero p] (hp : 0 < p) : CyclicPart p ⟨p, hp⟩ :=
  CyclicPart.ofFun fun z : ZMod p => ⟨z.val, ZMod.val_lt z⟩

/-- The canonical generator is cyclic in `overline{C}_p`. -/
theorem isCyclic_cyclicGen (p : ℕ) [NeZero p] (hp : 0 < p) :
    (cyclicMinion p).IsCyclic (Quotient.mk (cyclicShiftSetoid p ⟨p, hp⟩) (cyclicGen p hp)) := by
  change Quotient.mk _ ((cyclicGen p hp).minor (cyclicShift ⟨p, hp⟩)) = Quotient.mk _ _
  apply Quotient.sound
  refine cyclicShiftEquiv_iff_indexOf.mpr ⟨-1, fun z => ?_⟩
  exact (CyclicPart.indexOf_minor (cyclicGen p hp) (cyclicShift ⟨p, hp⟩) (z + -1)).trans (by
    have hidx : ∀ w : ZMod p, (cyclicGen p hp).indexOf w = ⟨w.val, ZMod.val_lt w⟩ := fun w =>
      CyclicPart.indexOf_ofFun (fun y : ZMod p => (⟨y.val, ZMod.val_lt y⟩ : Fin (⟨p, hp⟩ : ℕ+))) w
    rw [hidx, hidx]
    apply Fin.ext
    have hz1 : ((z + -1 + 1 : ZMod p)).val = z.val := by simp
    have hadd : ((z + -1).val + 1) % p = (z + -1 + 1 : ZMod p).val := by
      rw [ZMod.val_add (z + -1) 1]
      have h1 : (1 : ZMod p).val = 1 % p := by simpa using ZMod.val_natCast (n := p) 1
      rw [h1, Nat.add_mod_mod]
    change ((z + -1).val + 1) % p = z.val
    rw [hadd, hz1])

private theorem minor_iterate_cyclicShift {M : Minion} {n : ℕ+} {f : M.Elem n}
    (hf : M.IsCyclic f) (k : ℕ) : M.minor f ((cyclicShift n)^[k]) = f := by
  induction k with
  | zero => exact M.minor_id f
  | succ k ih =>
    rw [Function.iterate_succ, M.minor_comp f ((cyclicShift n)^[k]) (cyclicShift n), hf, ih]

private theorem iterate_cyclicShift_val {n : ℕ+} (k : ℕ) (i : Fin n) :
    ((cyclicShift n)^[k] i).val = (i.val + k) % n := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt i.isLt]
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    change (((cyclicShift n)^[k] i).val + 1) % n = (i.val + (k + 1)) % n
    rw [ih, Nat.mod_add_mod, Nat.add_assoc]

/-- **Lemma `le:cyclic`** (`main.tex:2496-2521`): A minion `M` contains a cyclic element of arity
`p` (for any `p > 0`, in particular prime `p`) if and only if `overline{C}_p → M`. -/
theorem hasMinionHom_cyclicMinion_iff (M : Minion) (p : ℕ) [NeZero p] (hp : 0 < p) :
    HasMinionHom (cyclicMinion p) M ↔ ∃ f : M.Elem ⟨p, hp⟩, M.IsCyclic f := by
  constructor
  · rintro ⟨α⟩
    exact ⟨α.toFun (Quotient.mk _ (cyclicGen p hp)), α.map_isCyclic (isCyclic_cyclicGen p hp)⟩
  · rintro ⟨f, hf⟩
    let piOf {n : ℕ+} (ω : CyclicPart p n) : Fin (⟨p, hp⟩ : ℕ+) → Fin n :=
      fun i => ω.indexOf (i.val : ZMod p)
    refine ⟨⟨fun {n} q => Quotient.liftOn q (fun ω => M.minor f (piOf ω)) ?_, ?_⟩⟩
    · intro ω₁ ω₂ hrel
      obtain ⟨m, hm⟩ := cyclicShiftEquiv_iff_indexOf.mp hrel
      have hcomp : piOf ω₂ = piOf ω₁ ∘ (cyclicShift ⟨p, hp⟩)^[m.val] := by
        funext i
        dsimp only [piOf, Function.comp_apply]
        have hval := iterate_cyclicShift_val (n := ⟨p, hp⟩) m.val i
        change ω₂.indexOf (i.val : ZMod p) =
          ω₁.indexOf (((cyclicShift ⟨p, hp⟩)^[m.val] i).val : ZMod p)
        rw [hval]
        change ω₂.indexOf (i.val : ZMod p) = ω₁.indexOf (((i.val + m.val) % p : ℕ) : ZMod p)
        have hcast : (((i.val + m.val) % p : ℕ) : ZMod p) = (i.val : ZMod p) + m := by
          rw [ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_zmod_val]
        rw [hcast, hm]
      exact ((congrArg (M.minor f) hcomp).trans
        ((M.minor_comp f (piOf ω₁) ((cyclicShift ⟨p, hp⟩)^[m.val])).trans
          (by rw [minor_iterate_cyclicShift hf]))).symm
    · intro n m q π
      refine Quotient.inductionOn q fun ω => ?_
      change M.minor f (piOf (ω.minor π)) = M.minor (M.minor f (piOf ω)) π
      rw [← M.minor_comp f π (piOf ω)]
      congr 1; funext i
      exact ω.indexOf_minor π _

/-- The disjoint union minion `overline{C} = ⨆_{p prime} overline{C}_p` (`main.tex:2523-2524`). -/
@[expose] def allCyclicMinion : Minion :=
  Minion.disjointUnion fun q : PrimeIdx =>
    let _ : NeZero q.val := ⟨q.prop.ne_zero⟩
    cyclicMinion q.val

/-- **Corollary `le:minion_all_cyclic`** (`main.tex:2526-2529`): `M` contains a cyclic element of
every prime arity if and only if `overline{C} → M`. -/
theorem hasMinionHom_allCyclicMinion_iff (M : Minion) :
    HasMinionHom allCyclicMinion M ↔
      ∀ (p : ℕ) (hp : Nat.Prime p), ∃ f : M.Elem ⟨p, hp.pos⟩, M.IsCyclic f := by
  rw [allCyclicMinion, Minion.hasMinionHom_disjointUnion_iff]
  constructor
  · intro h p hp
    have : NeZero p := ⟨hp.ne_zero⟩
    exact (hasMinionHom_cyclicMinion_iff M p hp.pos).mp (h ⟨p, hp⟩)
  · intro h q
    have : NeZero q.val := ⟨q.prop.ne_zero⟩
    exact (hasMinionHom_cyclicMinion_iff M q.val q.prop.pos).mpr (h q.val q.prop)

/-- A minion contains a cyclic element of some arity `≥ 2` iff it contains one of some prime arity
(`main.tex:499-500`). -/
theorem exists_cyclic_ge_two_iff_prime (M : Minion) :
    (∃ (n : ℕ+), 2 ≤ (n : ℕ) ∧ ∃ f : M.Elem n, M.IsCyclic f) ↔
      ∃ (p : ℕ) (hp : Nat.Prime p), ∃ f : M.Elem ⟨p, hp.pos⟩, M.IsCyclic f := by
  constructor
  · rintro ⟨n, hn, f, hf⟩
    let p := n.val.minFac
    have hp : Nat.Prime p := Nat.minFac_prime (by omega)
    have hdvd : p ∣ n.val := Nat.minFac_dvd n.val
    let π : Fin n → Fin (⟨p, hp.pos⟩ : ℕ+) := fun i => ⟨i.val % p, Nat.mod_lt _ hp.pos⟩
    refine ⟨p, hp, M.minor f π, ?_⟩
    rw [Minion.isCyclic_iff] at hf
    change M.minor (M.minor f π) (cyclicShift ⟨p, hp.pos⟩) = M.minor f π
    rw [← M.minor_comp f (cyclicShift ⟨p, hp.pos⟩) π]
    have hcomm : cyclicShift ⟨p, hp.pos⟩ ∘ π = π ∘ cyclicShift n := by
      funext i; apply Fin.ext
      change (i.val % p + 1) % p = ((i.val + 1) % n.val) % p
      rw [Nat.mod_add_mod, Nat.mod_mod_of_dvd _ hdvd]
    rw [hcomm]
    exact (M.minor_comp f π (cyclicShift n)).trans (by rw [hf])
  · rintro ⟨p, hp, f, hf⟩
    exact ⟨⟨p, hp.pos⟩, hp.two_le, f, hf⟩

/-! ### Expansion Helpers for Finite Sums over `Fin (k : ℕ+)` -/

/-- Expand a sum over `Fin (2 : ℕ+)`. -/
theorem sum_fin_pnat2 (f : Fin (2 : ℕ+) → ℕ) :
    ∑ i : Fin (2 : ℕ+), f i = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ :=
  Fin.sum_univ_two f

/-- Expand a sum over `Fin (3 : ℕ+)`. -/
theorem sum_fin_pnat3 (f : Fin (3 : ℕ+) → ℕ) :
    ∑ i : Fin (3 : ℕ+), f i = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ :=
  Fin.sum_univ_three f

/-- Expand a sum over `Fin (4 : ℕ+)`. -/
theorem sum_fin_pnat4 (f : Fin (4 : ℕ+) → ℕ) :
    ∑ i : Fin (4 : ℕ+), f i =
      f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ + f ⟨3, by decide⟩ :=
  Fin.sum_univ_four f

/-- Expand a sum over `Fin (5 : ℕ+)`. -/
theorem sum_fin_pnat5 (f : Fin (5 : ℕ+) → ℕ) :
    ∑ i : Fin (5 : ℕ+), f i =
      f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ + f ⟨3, by decide⟩ +
        f ⟨4, by decide⟩ :=
  Fin.sum_univ_five f

/-! ### Block Cardinalities on `overline{C}` and Finite Description `D` (`main.tex:2595-2615`) -/

/-- Well-defined cardinality of the `i`-th block on `overline{C}_p(n)`. -/
@[expose] def cyclicCard {p : ℕ} [NeZero p] {n : ℕ+}
    (q : (cyclicMinion p).Elem n) (i : Fin n) : ℕ :=
  Quotient.liftOn q (fun ω => (ω.part i).card) (fun _ _ h => h.card_eq i)

/-- Well-defined cardinality of the `i`-th block on `overline{C}(n)`. -/
@[expose] def allCyclicCard {n : ℕ+} (x : allCyclicMinion.Elem n) (i : Fin n) : ℕ :=
  let _ : NeZero x.1.val := ⟨x.1.prop.ne_zero⟩
  cyclicCard x.2 i

/-- Sum of block cardinalities of `x ∈ overline{C}(n)` equals its prime index `x.1.val`. -/
theorem allCyclicCard_sum {n : ℕ+} (x : allCyclicMinion.Elem n) :
    ∑ i : Fin n, allCyclicCard x i = x.1.val := by
  rcases x with ⟨q, e⟩
  have : NeZero q.val := ⟨q.prop.ne_zero⟩
  refine Quotient.inductionOn e fun ω => ω.sum_card

/-- Block cardinalities add across preimages under minoring. -/
theorem allCyclicCard_minor {n m : ℕ+} (x : allCyclicMinion.Elem n)
    (π : Fin n → Fin m) (j : Fin m) :
    allCyclicCard (allCyclicMinion.minor x π) j =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => π i = j), allCyclicCard x i := by
  rcases x with ⟨q, e⟩
  have : NeZero q.val := ⟨q.prop.ne_zero⟩
  refine Quotient.inductionOn e fun ω => ω.card_minor π j

/-- Helper lifting a `CyclicPart` on prime `q` into `allCyclicMinion`. -/
@[expose] def mkAllCyclic (q : PrimeIdx) {n : ℕ+}
    (f : ZMod q.val → Fin n) : allCyclicMinion.Elem n :=
  let _ : NeZero q.val := ⟨q.prop.ne_zero⟩
  ⟨q, Quotient.mk (cyclicShiftSetoid q.val n) (CyclicPart.ofFun f)⟩

/-- Minoring on `mkAllCyclic` composes the underlying labeling. -/
theorem mkAllCyclic_minor (q : PrimeIdx) {n m : ℕ+}
    (f : ZMod q.val → Fin n) (π : Fin n → Fin m) :
    allCyclicMinion.minor (mkAllCyclic q f) π = mkAllCyclic q (π ∘ f) := by
  have : NeZero q.val := ⟨q.prop.ne_zero⟩
  exact Sigma.ext rfl (heq_of_eq (congrArg (Quotient.mk _) (CyclicPart.ofFun_minor f π)))

/-- Shifting the input of `f` by `m : ZMod q` leaves `mkAllCyclic q f` unchanged. -/
theorem mkAllCyclic_eq_of_shift (q : PrimeIdx) {n : ℕ+}
    (f g : ZMod q.val → Fin n) (m : ZMod q.val) (h : ∀ z, f (z + m) = g z) :
    mkAllCyclic q f = mkAllCyclic q g := by
  have : NeZero q.val := ⟨q.prop.ne_zero⟩
  refine Sigma.ext rfl (heq_of_eq (Quotient.sound (cyclicShiftEquiv_iff_indexOf.mpr ⟨m,
    fun z => ?_⟩)))
  simp [CyclicPart.indexOf_ofFun, h]

/-- Properties constituting the finite rank-`3` description `D = {D_0, D_1, D_<, D_÷, D_=}`. -/
@[expose] def cyclicDescProp : Fin 5 → MinionProp allCyclicMinion
  | ⟨0, _⟩ => ⟨2, { x : allCyclicMinion.Elem 2 | allCyclicCard x ⟨0, by decide⟩ = 0 }⟩
  | ⟨1, _⟩ => ⟨2, { x : allCyclicMinion.Elem 2 | allCyclicCard x ⟨0, by decide⟩ = 1 }⟩
  | ⟨2, _⟩ => ⟨3, { x : allCyclicMinion.Elem 3 |
      allCyclicCard x ⟨0, by decide⟩ < allCyclicCard x ⟨1, by decide⟩ }⟩
  | ⟨3, _⟩ => ⟨3, { x : allCyclicMinion.Elem 3 |
      allCyclicCard x ⟨0, by decide⟩ ∣ allCyclicCard x ⟨1, by decide⟩ }⟩
  | ⟨4, _⟩ => ⟨3, { x : allCyclicMinion.Elem 3 |
      allCyclicCard x ⟨0, by decide⟩ = allCyclicCard x ⟨1, by decide⟩ }⟩

/-- The finite rank-`3` description `D = {D_0, D_1, D_<, D_÷, D_=}` on `overline{C}`
(`main.tex:2595-2615`). -/
@[expose] def cyclicDesc : Description allCyclicMinion where
  Idx := Fin 5
  prop := cyclicDescProp

/-- `cyclicDesc` is finite. -/
theorem cyclicDesc_isFinite : cyclicDesc.IsFinite := by
  change Finite (Fin 5)
  infer_instance

/-- Every property in `cyclicDesc` has arity `≤ 3`. -/
theorem cyclicDesc_ar_le_three (k : cyclicDesc.Idx) : (cyclicDesc.prop k).ar ≤ 3 := by
  change (cyclicDescProp k).ar ≤ 3
  rcases k with ⟨k, hk⟩
  interval_cases k <;> decide +revert

/-- `descEquiv cyclicDesc` preserves zero block cardinality. -/
theorem descEquiv_cyclic_card_zero {n : ℕ+} {x y : allCyclicMinion.Elem n}
    (h : descEquiv cyclicDesc x y) (i : Fin n) :
    allCyclicCard x i = 0 ↔ allCyclicCard y i = 0 := by
  let π : Fin n → Fin (2 : ℕ+) := fun j => if j = i then ⟨0, by decide⟩ else ⟨1, by decide⟩
  have h0 := h (⟨0, by decide⟩ : Fin 5) π
  change allCyclicCard (allCyclicMinion.minor x π) ⟨0, by decide⟩ = 0 ↔
    allCyclicCard (allCyclicMinion.minor y π) ⟨0, by decide⟩ = 0 at h0
  have hf : Finset.univ.filter (fun j : Fin n => π j = ⟨0, by decide⟩) = {i} := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, π]
    split_ifs with hji
    · simp [hji]
    · exact ⟨fun hc => (by decide : ¬ (⟨1, by decide⟩ : Fin 2) = ⟨0, by decide⟩) hc |>.elim,
        fun heq => (hji heq).elim⟩
  simpa only [allCyclicCard_minor, hf, Finset.sum_singleton] using h0

/-- `descEquiv cyclicDesc` preserves unit block cardinality. -/
theorem descEquiv_cyclic_card_one {n : ℕ+} {x y : allCyclicMinion.Elem n}
    (h : descEquiv cyclicDesc x y) (i : Fin n) :
    allCyclicCard x i = 1 ↔ allCyclicCard y i = 1 := by
  let π : Fin n → Fin (2 : ℕ+) := fun j => if j = i then ⟨0, by decide⟩ else ⟨1, by decide⟩
  have h1 := h (⟨1, by decide⟩ : Fin 5) π
  change allCyclicCard (allCyclicMinion.minor x π) ⟨0, by decide⟩ = 1 ↔
    allCyclicCard (allCyclicMinion.minor y π) ⟨0, by decide⟩ = 1 at h1
  have hf : Finset.univ.filter (fun j : Fin n => π j = ⟨0, by decide⟩) = {i} := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, π]
    split_ifs with hji
    · simp [hji]
    · exact ⟨fun hc => (by decide : ¬ (⟨1, by decide⟩ : Fin 2) = ⟨0, by decide⟩) hc |>.elim,
        fun heq => (hji heq).elim⟩
  simpa only [allCyclicCard_minor, hf, Finset.sum_singleton] using h1

/-- `descEquiv cyclicDesc` preserves strict inequality between distinct block cardinalities. -/
theorem descEquiv_cyclic_card_lt {n : ℕ+} {x y : allCyclicMinion.Elem n}
    (h : descEquiv cyclicDesc x y) {i j : Fin n} (hij : i ≠ j) :
    allCyclicCard x i < allCyclicCard x j ↔ allCyclicCard y i < allCyclicCard y j := by
  let π : Fin n → Fin (3 : ℕ+) := fun k =>
    if k = i then ⟨0, by decide⟩ else if k = j then ⟨1, by decide⟩ else ⟨2, by decide⟩
  have h2 := h (⟨2, by decide⟩ : Fin 5) π
  change allCyclicCard (allCyclicMinion.minor x π) ⟨0, by decide⟩ <
      allCyclicCard (allCyclicMinion.minor x π) ⟨1, by decide⟩ ↔
    allCyclicCard (allCyclicMinion.minor y π) ⟨0, by decide⟩ <
      allCyclicCard (allCyclicMinion.minor y π) ⟨1, by decide⟩ at h2
  have hf0 : Finset.univ.filter (fun k : Fin n => π k = ⟨0, by decide⟩) = {i} := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, π]
    split_ifs <;> simp_all
  have hf1 : Finset.univ.filter (fun k : Fin n => π k = ⟨1, by decide⟩) = {j} := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, π]
    split_ifs with hki hkj
    · subst hki
      exact ⟨fun hc => (by decide : ¬ (⟨0, by decide⟩ : Fin 3) = ⟨1, by decide⟩) hc |>.elim,
        fun heq => (hij heq).elim⟩
    · exact ⟨fun _ => hkj, fun _ => rfl⟩
    · exact ⟨fun hc => (by decide : ¬ (⟨2, by decide⟩ : Fin 3) = ⟨1, by decide⟩) hc |>.elim,
        fun heq => (hkj heq).elim⟩
  simpa only [allCyclicCard_minor, hf0, hf1, Finset.sum_singleton] using h2

/-- `descEquiv cyclicDesc` preserves equality between distinct block cardinalities. -/
theorem descEquiv_cyclic_card_eq {n : ℕ+} {x y : allCyclicMinion.Elem n}
    (h : descEquiv cyclicDesc x y) {i j : Fin n} (hij : i ≠ j) :
    allCyclicCard x i = allCyclicCard x j ↔ allCyclicCard y i = allCyclicCard y j := by
  have hlt1 := descEquiv_cyclic_card_lt h hij
  have hlt2 := descEquiv_cyclic_card_lt h hij.symm
  omega

/-- `descEquiv cyclicDesc` preserves divisibility between distinct block cardinalities. -/
theorem descEquiv_cyclic_card_dvd {n : ℕ+} {x y : allCyclicMinion.Elem n}
    (h : descEquiv cyclicDesc x y) {i j : Fin n} (hij : i ≠ j) :
    allCyclicCard x i ∣ allCyclicCard x j ↔ allCyclicCard y i ∣ allCyclicCard y j := by
  let π : Fin n → Fin (3 : ℕ+) := fun k =>
    if k = i then ⟨0, by decide⟩ else if k = j then ⟨1, by decide⟩ else ⟨2, by decide⟩
  have h3 := h (⟨3, by decide⟩ : Fin 5) π
  change allCyclicCard (allCyclicMinion.minor x π) ⟨0, by decide⟩ ∣
      allCyclicCard (allCyclicMinion.minor x π) ⟨1, by decide⟩ ↔
    allCyclicCard (allCyclicMinion.minor y π) ⟨0, by decide⟩ ∣
      allCyclicCard (allCyclicMinion.minor y π) ⟨1, by decide⟩ at h3
  have hf0 : Finset.univ.filter (fun k : Fin n => π k = ⟨0, by decide⟩) = {i} := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, π]
    split_ifs <;> simp_all
  have hf1 : Finset.univ.filter (fun k : Fin n => π k = ⟨1, by decide⟩) = {j} := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, π]
    split_ifs with hki hkj
    · subst hki
      exact ⟨fun hc => (by decide : ¬ (⟨0, by decide⟩ : Fin 3) = ⟨1, by decide⟩) hc |>.elim,
        fun heq => (hij heq).elim⟩
    · exact ⟨fun _ => hkj, fun _ => rfl⟩
    · exact ⟨fun hc => (by decide : ¬ (⟨2, by decide⟩ : Fin 3) = ⟨1, by decide⟩) hc |>.elim,
        fun heq => (hkj heq).elim⟩
  simpa only [allCyclicCard_minor, hf0, hf1, Finset.sum_singleton] using h3

/-! ### Grid and Triangular-Slice Interpretations over `overline{C}` (`main.tex:2531-2828`) -/

/-- Projection maps `(1, 2, 3, 3)` and `(1, 2, i, 3)` for `E_i^I` over `overline{C}`. -/
@[expose] def cyclicEProj (idx : Fin 2) : Fin 2 → (Fin (4 : ℕ+) → Fin (3 : ℕ+))
  | ⟨0, _⟩ => fun
    | ⟨0, _⟩ => ⟨0, by decide⟩
    | ⟨1, _⟩ => ⟨1, by decide⟩
    | ⟨2, _⟩ => ⟨2, by decide⟩
    | ⟨3, _⟩ => ⟨2, by decide⟩
  | ⟨1, _⟩ => fun
    | ⟨0, _⟩ => ⟨0, by decide⟩
    | ⟨1, _⟩ => ⟨1, by decide⟩
    | ⟨2, _⟩ => ⟨idx.val, by have := idx.isLt; change idx.val < 3; omega⟩
    | ⟨3, _⟩ => ⟨2, by decide⟩

/-- The `Σ_Γ`-interpretation `I` of the 2D grid over `overline{C}` (`main.tex:2538-2554`). -/
@[expose] def cyclicGridInterp : Interpretation gridSig allCyclicMinion where
  dom := ⟨3, Set.univ⟩
  rel
    | .O => ⟨3, { x : allCyclicMinion.Elem 3 |
        allCyclicCard x ⟨0, by decide⟩ = 0 ∧ allCyclicCard x ⟨1, by decide⟩ = 0 }⟩
    | .E1 => ⟨4, { x : allCyclicMinion.Elem 4 | allCyclicCard x ⟨2, by decide⟩ = 1 }⟩
    | .E2 => ⟨4, { x : allCyclicMinion.Elem 4 | allCyclicCard x ⟨2, by decide⟩ = 1 }⟩
  proj
    | .O, _ => id
    | .E1, j => cyclicEProj ⟨0, by decide⟩ j
    | .E2, j => cyclicEProj ⟨1, by decide⟩ j

theorem cyclicGridInterp_rel_E1 :
    cyclicGridInterp.rel .E1 =
      ⟨4, { x : allCyclicMinion.Elem 4 | allCyclicCard x ⟨2, by decide⟩ = 1 }⟩ := rfl

theorem cyclicGridInterp_rel_E2 :
    cyclicGridInterp.rel .E2 =
      ⟨4, { x : allCyclicMinion.Elem 4 | allCyclicCard x ⟨2, by decide⟩ = 1 }⟩ := rfl

/-- The `Σ_∇`-interpretation `I` of triangular slices over `overline{C}`
(`main.tex:2813-2822`). -/
@[expose] def cyclicTriInterp : Interpretation triangleSig allCyclicMinion where
  dom := ⟨3, Set.univ⟩
  rel
    | .O => ⟨3, { x : allCyclicMinion.Elem 3 |
        allCyclicCard x ⟨0, by decide⟩ = 0 ∧ allCyclicCard x ⟨1, by decide⟩ = 0 }⟩
    | .W => ⟨3, { x : allCyclicMinion.Elem 3 | allCyclicCard x ⟨2, by decide⟩ = 0 }⟩
    | .E1 => ⟨4, { x : allCyclicMinion.Elem 4 | allCyclicCard x ⟨2, by decide⟩ = 1 }⟩
    | .E2 => ⟨4, { x : allCyclicMinion.Elem 4 | allCyclicCard x ⟨2, by decide⟩ = 1 }⟩
  proj
    | .O, _ => id
    | .W, _ => id
    | .E1, j => cyclicEProj ⟨0, by decide⟩ j
    | .E2, j => cyclicEProj ⟨1, by decide⟩ j

theorem cyclicTriInterp_rel_W :
    cyclicTriInterp.rel .W =
      ⟨3, { x : allCyclicMinion.Elem 3 | allCyclicCard x ⟨2, by decide⟩ = 0 }⟩ := rfl

private theorem cyclicTriInterp_restrict_rel (q : PrimeIdx) (R : triangleSig.Sym) :
    (cyclicTriInterp.restrictSummand q).rel R =
      ⟨(cyclicTriInterp.rel R).ar,
        {g | (⟨q, g⟩ : allCyclicMinion.Elem (cyclicTriInterp.rel R).ar) ∈
          (cyclicTriInterp.rel R).pred}⟩ := rfl

private theorem cyclicTriInterp_restrict_proj (q : PrimeIdx) (R : triangleSig.Sym)
    (i : Fin (triangleSig.ar R)) :
    (cyclicTriInterp.restrictSummand q).proj R i = cyclicTriInterp.proj R i := rfl

/-- Claim 1 (both §6.5.1 and §6.5.2): For every prime `q`, the restricted interpretation
`S_{I_q}` over `overline{C}_q` is homomorphically equivalent to the triangular slice `∇_{q+2}`. -/
theorem cyclicTriInterp_summand_homEquiv (q : PrimeIdx) :
    HasHom (globalStruct (cyclicTriInterp.restrictSummand q))
      (triangleStruct ⟨q.val + 2, by omega⟩) ∧
    HasHom (triangleStruct ⟨q.val + 2, by omega⟩)
      (globalStruct (cyclicTriInterp.restrictSummand q)) := by
  have : NeZero q.val := ⟨q.prop.ne_zero⟩
  have hcardSum : ∀ (x : (cyclicMinion q.val).Elem 3),
      cyclicCard x ⟨0, by decide⟩ + cyclicCard x ⟨1, by decide⟩ +
        cyclicCard x ⟨2, by decide⟩ = q.val := fun x => by
    have h := allCyclicCard_sum (⟨q, x⟩ : allCyclicMinion.Elem 3)
    rw [sum_fin_pnat3] at h
    exact h
  have hcardMinor : ∀ (e : (cyclicMinion q.val).Elem 4) (π : Fin (4 : ℕ+) → Fin (3 : ℕ+))
      (j : Fin (3 : ℕ+)), cyclicCard ((cyclicMinion q.val).minor e π) j =
        ∑ i : Fin (4 : ℕ+), if π i = j then cyclicCard e i else 0 := fun e π j => by
    have h := allCyclicCard_minor (⟨q, e⟩ : allCyclicMinion.Elem 4) π j
    rw [Finset.sum_filter] at h
    exact h
  constructor
  · -- Forward homomorphism `F : S_{I_q} → ∇_{q+2}`
    refine ⟨⟨fun u =>
        ⟨⟨⟨cyclicCard (n := 3) u.1 ⟨0, by decide⟩ + 1, Nat.succ_pos _⟩,
          ⟨cyclicCard (n := 3) u.1 ⟨1, by decide⟩ + 1, Nat.succ_pos _⟩⟩,
          by
            have := hcardSum u.1
            change (cyclicCard (n := 3) u.1 ⟨0, by decide⟩ + 1) +
              (cyclicCard (n := 3) u.1 ⟨1, by decide⟩ + 1) ≤ q.val + 2
            omega⟩, ?_⟩⟩
    intro R t ht
    obtain ⟨w, hw, hproj⟩ := ht
    dsimp only [cyclicTriInterp_restrict_rel, cyclicTriInterp_restrict_proj] at w hw hproj
    cases R with
    | O =>
      dsimp only [cyclicTriInterp] at w hw hproj
      have h0 : (t 0).1 = (cyclicMinion q.val).minor w id := hproj 0
      rw [(cyclicMinion q.val).minor_id] at h0
      have hw0 : cyclicCard (n := 3) (t 0).1 ⟨0, by decide⟩ = 0 ∧
          cyclicCard (n := 3) (t 0).1 ⟨1, by decide⟩ = 0 := by
        dsimp only [allCyclicCard] at hw
        rw [h0]; exact hw
      change GridPt.mk ⟨cyclicCard (n := 3) (t 0).1 ⟨0, by decide⟩ + 1, _⟩
        ⟨cyclicCard (n := 3) (t 0).1 ⟨1, by decide⟩ + 1, _⟩ = ⟨1, 1⟩
      exact congrArg₂ GridPt.mk
        (PNat.eq (by change cyclicCard (n := 3) (t 0).1 ⟨0, by decide⟩ + 1 = 1; omega))
        (PNat.eq (by change cyclicCard (n := 3) (t 0).1 ⟨1, by decide⟩ + 1 = 1; omega))
    | W =>
      dsimp only [cyclicTriInterp] at w hw hproj
      have h0 : (t 0).1 = (cyclicMinion q.val).minor w id := hproj 0
      rw [(cyclicMinion q.val).minor_id] at h0
      have hw2 : cyclicCard (n := 3) (t 0).1 ⟨2, by decide⟩ = 0 := by
        dsimp only [allCyclicCard] at hw
        rw [h0]; exact hw
      have hs := hcardSum (t 0).1
      change (cyclicCard (n := 3) (t 0).1 ⟨0, by decide⟩ + 1) +
        (cyclicCard (n := 3) (t 0).1 ⟨1, by decide⟩ + 1) = q.val + 2
      omega
    | E1 =>
      dsimp only [cyclicTriInterp] at w hw hproj
      have hw1 : cyclicCard (n := 4) w ⟨2, by decide⟩ = 1 := hw
      have ht0 : (t 0).1 =
        (cyclicMinion q.val).minor w (cyclicEProj ⟨0, by decide⟩ ⟨0, by decide⟩) :=
        hproj ⟨0, by decide⟩
      have ht1 : (t 1).1 =
        (cyclicMinion q.val).minor w (cyclicEProj ⟨0, by decide⟩ ⟨1, by decide⟩) :=
        hproj ⟨1, by decide⟩
      have hx0 : cyclicCard (n := 3) (t 0).1 ⟨0, by decide⟩ =
          cyclicCard (n := 4) w ⟨0, by decide⟩ := by
        rw [ht0, hcardMinor, sum_fin_pnat4]; simp [cyclicEProj]
      have hy0 : cyclicCard (n := 3) (t 0).1 ⟨1, by decide⟩ =
          cyclicCard (n := 4) w ⟨1, by decide⟩ := by
        rw [ht0, hcardMinor, sum_fin_pnat4]; simp [cyclicEProj]
      have hx1 : cyclicCard (n := 3) (t 1).1 ⟨0, by decide⟩ =
          cyclicCard (n := 4) w ⟨0, by decide⟩ + cyclicCard (n := 4) w ⟨2, by decide⟩ := by
        rw [ht1, hcardMinor, sum_fin_pnat4]; simp [cyclicEProj]
      have hy1 : cyclicCard (n := 3) (t 1).1 ⟨1, by decide⟩ =
          cyclicCard (n := 4) w ⟨1, by decide⟩ := by
        rw [ht1, hcardMinor, sum_fin_pnat4]; simp [cyclicEProj]
      change GridPt.mk ⟨cyclicCard (n := 3) (t 1).1 ⟨0, by decide⟩ + 1, _⟩
        ⟨cyclicCard (n := 3) (t 1).1 ⟨1, by decide⟩ + 1, _⟩ =
        ⟨⟨cyclicCard (n := 3) (t 0).1 ⟨0, by decide⟩ + 1, _⟩ + 1,
         ⟨cyclicCard (n := 3) (t 0).1 ⟨1, by decide⟩ + 1, _⟩⟩
      exact congrArg₂ GridPt.mk
        (PNat.eq (by
          change cyclicCard (n := 3) (t 1).1 ⟨0, by decide⟩ + 1 =
            (cyclicCard (n := 3) (t 0).1 ⟨0, by decide⟩ + 1) + 1
          omega))
        (PNat.eq (by
          change cyclicCard (n := 3) (t 1).1 ⟨1, by decide⟩ + 1 =
            cyclicCard (n := 3) (t 0).1 ⟨1, by decide⟩ + 1
          omega))
    | E2 =>
      dsimp only [cyclicTriInterp] at w hw hproj
      have hw1 : cyclicCard (n := 4) w ⟨2, by decide⟩ = 1 := hw
      have ht0 : (t 0).1 =
        (cyclicMinion q.val).minor w (cyclicEProj ⟨1, by decide⟩ ⟨0, by decide⟩) :=
        hproj ⟨0, by decide⟩
      have ht1 : (t 1).1 =
        (cyclicMinion q.val).minor w (cyclicEProj ⟨1, by decide⟩ ⟨1, by decide⟩) :=
        hproj ⟨1, by decide⟩
      have hx0 : cyclicCard (n := 3) (t 0).1 ⟨0, by decide⟩ =
          cyclicCard (n := 4) w ⟨0, by decide⟩ := by
        rw [ht0, hcardMinor, sum_fin_pnat4]; simp [cyclicEProj]
      have hy0 : cyclicCard (n := 3) (t 0).1 ⟨1, by decide⟩ =
          cyclicCard (n := 4) w ⟨1, by decide⟩ := by
        rw [ht0, hcardMinor, sum_fin_pnat4]; simp [cyclicEProj]
      have hx1 : cyclicCard (n := 3) (t 1).1 ⟨0, by decide⟩ =
          cyclicCard (n := 4) w ⟨0, by decide⟩ := by
        rw [ht1, hcardMinor, sum_fin_pnat4]; simp [cyclicEProj]
      have hy1 : cyclicCard (n := 3) (t 1).1 ⟨1, by decide⟩ =
          cyclicCard (n := 4) w ⟨1, by decide⟩ + cyclicCard (n := 4) w ⟨2, by decide⟩ := by
        rw [ht1, hcardMinor, sum_fin_pnat4]; simp [cyclicEProj]
      change GridPt.mk ⟨cyclicCard (n := 3) (t 1).1 ⟨0, by decide⟩ + 1, _⟩
        ⟨cyclicCard (n := 3) (t 1).1 ⟨1, by decide⟩ + 1, _⟩ =
        ⟨⟨cyclicCard (n := 3) (t 0).1 ⟨0, by decide⟩ + 1, _⟩,
         ⟨cyclicCard (n := 3) (t 0).1 ⟨1, by decide⟩ + 1, _⟩ + 1⟩
      exact congrArg₂ GridPt.mk
        (PNat.eq (by
          change cyclicCard (n := 3) (t 1).1 ⟨0, by decide⟩ + 1 =
            cyclicCard (n := 3) (t 0).1 ⟨0, by decide⟩ + 1
          omega))
        (PNat.eq (by
          change cyclicCard (n := 3) (t 1).1 ⟨1, by decide⟩ + 1 =
            (cyclicCard (n := 3) (t 0).1 ⟨1, by decide⟩ + 1) + 1
          omega))
  · -- Backward homomorphism `H : ∇_{q+2} → S_{I_q}`
    let mk3 (m n : ℕ) : (cyclicMinion q.val).Elem 3 :=
      Quotient.mk (cyclicShiftSetoid q.val 3) (CyclicPart.ofFun fun z : ZMod q.val =>
        if z.val < m - 1 then ⟨0, by decide⟩
        else if q.val - (n - 1) ≤ z.val then ⟨1, by decide⟩
        else ⟨2, by decide⟩)
    refine ⟨⟨fun u => ⟨mk3 u.1.fst.val u.1.snd.val, trivial⟩, ?_⟩⟩
    intro R t ht
    change ∃ w : (cyclicMinion q.val).Elem (cyclicTriInterp.rel R).ar,
      (⟨q, w⟩ : allCyclicMinion.Elem (cyclicTriInterp.rel R).ar) ∈ (cyclicTriInterp.rel R).pred ∧
      ∀ j : Fin (triangleSig.ar R),
        mk3 (t j).1.fst.val (t j).1.snd.val =
          (cyclicMinion q.val).minor w (cyclicTriInterp.proj R j)
    cases R with
    | O =>
      have h0 : (t 0).1 = ⟨1, 1⟩ := ht
      refine ⟨mk3 1 1, ?_, fun j => ?_⟩
      · change cyclicCard (mk3 1 1) ⟨0, by decide⟩ = 0 ∧ cyclicCard (mk3 1 1) ⟨1, by decide⟩ = 0
        have hlt : ∀ z : ZMod q.val, ¬ (z.val < 0) := fun _ => Nat.not_lt_zero _
        have hge : ∀ z : ZMod q.val, ¬ (q.val ≤ z.val) := fun z => not_le.mpr (ZMod.val_lt z)
        constructor <;>
          (change (Finset.univ.filter _).card = 0
           rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
           intro z _; simp [hlt z, hge z])
      · fin_cases j
        symm
        change (cyclicMinion q.val).minor (mk3 1 1) id = mk3 (t 0).1.fst.val (t 0).1.snd.val
        rw [(cyclicMinion q.val).minor_id, h0]; rfl
    | W =>
      have hW : (t 0).1.fst.val + (t 0).1.snd.val = q.val + 2 := ht
      refine ⟨mk3 (t 0).1.fst.val (t 0).1.snd.val, ?_, fun j => ?_⟩
      · change cyclicCard (mk3 (t 0).1.fst.val (t 0).1.snd.val) ⟨2, by decide⟩ = 0
        change (Finset.univ.filter _).card = 0
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro z _
        have h1 := (t 0).1.fst.pos; have h2 := (t 0).1.snd.pos
        by_cases hz : z.val < (t 0).1.fst.val - 1
        · simp [hz]
        · have hge : q.val - ((t 0).1.snd.val - 1) ≤ z.val := by omega
          simp [hz, hge]
      · fin_cases j
        exact ((cyclicMinion q.val).minor_id _).symm
    | E1 =>
      have hE : (t 1).1 = ⟨(t 0).1.fst + 1, (t 0).1.snd⟩ := ht
      set m := (t 0).1.fst.val; set n := (t 0).1.snd.val
      have hm1 : 1 ≤ m := (t 0).1.fst.pos
      have hn1 : 1 ≤ n := (t 0).1.snd.pos
      have hsum : m + 1 + n ≤ q.val + 2 := by
        have := (t 1).2; rw [hE] at this; exact this
      let w : (cyclicMinion q.val).Elem 4 :=
        Quotient.mk (cyclicShiftSetoid q.val 4) (CyclicPart.ofFun fun z : ZMod q.val =>
          if z.val < m - 1 then ⟨0, by decide⟩
          else if z.val = m - 1 then ⟨2, by decide⟩
          else if q.val - (n - 1) ≤ z.val then ⟨1, by decide⟩
          else ⟨3, by decide⟩)
      refine ⟨w, ?_, fun j => ?_⟩
      · change (Finset.univ.filter _).card = 1
        have hfilt : Finset.univ.filter (fun z : ZMod q.val =>
            (if z.val < m - 1 then (⟨0, by decide⟩ : Fin (4 : ℕ+))
             else if z.val = m - 1 then ⟨2, by decide⟩
             else if q.val - (n - 1) ≤ z.val then ⟨1, by decide⟩
             else ⟨3, by decide⟩) = ⟨2, by decide⟩) = {((m - 1 : ℕ) : ZMod q.val)} := by
          ext z
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro hz
            split_ifs at hz with h1 h2 h3
            · exact (by decide : ¬ (⟨0, by decide⟩ : Fin (4 : ℕ+)) = ⟨2, by decide⟩) hz |>.elim
            · rw [← h2, ZMod.natCast_zmod_val]
            · exact (by decide : ¬ (⟨1, by decide⟩ : Fin (4 : ℕ+)) = ⟨2, by decide⟩) hz |>.elim
            · exact (by decide : ¬ (⟨3, by decide⟩ : Fin (4 : ℕ+)) = ⟨2, by decide⟩) hz |>.elim
          · rintro rfl
            have hv : (((m - 1 : ℕ) : ZMod q.val)).val = m - 1 :=
              ZMod.val_natCast_of_lt (by omega)
            simp [hv]
        rw [hfilt, Finset.card_singleton]
      · fin_cases j
        · change mk3 m n = Quotient.mk _ ((CyclicPart.ofFun _).minor _)
          exact ((congrArg (Quotient.mk _) (CyclicPart.ofFun_minor _ _)).trans
            (congrArg (Quotient.mk _) (congrArg CyclicPart.ofFun (funext fun z => by
              dsimp only [cyclicTriInterp, Function.comp_apply, cyclicEProj]
              split_ifs <;> first | rfl | (exfalso; omega))))).symm
        · have hf1 : (t 1).1.fst.val = m + 1 := by rw [hE]; rfl
          have hs1 : (t 1).1.snd.val = n := by rw [hE]
          change mk3 (t 1).1.fst.val (t 1).1.snd.val = Quotient.mk _ ((CyclicPart.ofFun _).minor _)
          rw [hf1, hs1]
          exact ((congrArg (Quotient.mk _) (CyclicPart.ofFun_minor _ _)).trans
            (congrArg (Quotient.mk _) (congrArg CyclicPart.ofFun (funext fun z => by
              dsimp only [cyclicTriInterp, Function.comp_apply, cyclicEProj]
              split_ifs <;> first | rfl | (exfalso; omega))))).symm
    | E2 =>
      have hE : (t 1).1 = ⟨(t 0).1.fst, (t 0).1.snd + 1⟩ := ht
      set m := (t 0).1.fst.val; set n := (t 0).1.snd.val
      have hm1 : 1 ≤ m := (t 0).1.fst.pos
      have hn1 : 1 ≤ n := (t 0).1.snd.pos
      have hsum : m + (n + 1) ≤ q.val + 2 := by
        have := (t 1).2; rw [hE] at this; exact this
      let w : (cyclicMinion q.val).Elem 4 :=
        Quotient.mk (cyclicShiftSetoid q.val 4) (CyclicPart.ofFun fun z : ZMod q.val =>
          if z.val < m - 1 then ⟨0, by decide⟩
          else if q.val - (n - 1) ≤ z.val then ⟨1, by decide⟩
          else if z.val = q.val - n then ⟨2, by decide⟩
          else ⟨3, by decide⟩)
      refine ⟨w, ?_, fun j => ?_⟩
      · change (Finset.univ.filter _).card = 1
        have hfilt : Finset.univ.filter (fun z : ZMod q.val =>
            (if z.val < m - 1 then (⟨0, by decide⟩ : Fin (4 : ℕ+))
             else if q.val - (n - 1) ≤ z.val then ⟨1, by decide⟩
             else if z.val = q.val - n then ⟨2, by decide⟩
             else ⟨3, by decide⟩) = ⟨2, by decide⟩) = {((q.val - n : ℕ) : ZMod q.val)} := by
          ext z
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro hz
            split_ifs at hz with h1 h2 h3
            · exact (by decide : ¬ (⟨0, by decide⟩ : Fin (4 : ℕ+)) = ⟨2, by decide⟩) hz |>.elim
            · exact (by decide : ¬ (⟨1, by decide⟩ : Fin (4 : ℕ+)) = ⟨2, by decide⟩) hz |>.elim
            · rw [← h3, ZMod.natCast_zmod_val]
            · exact (by decide : ¬ (⟨3, by decide⟩ : Fin (4 : ℕ+)) = ⟨2, by decide⟩) hz |>.elim
          · rintro rfl
            have hv : (((q.val - n : ℕ) : ZMod q.val)).val = q.val - n :=
              ZMod.val_natCast_of_lt (by omega)
            simp [hv, show ¬ q.val - n < m - 1 by omega,
              show ¬ q.val - (n - 1) ≤ q.val - n by omega]
        rw [hfilt, Finset.card_singleton]
      · fin_cases j
        · change mk3 m n = Quotient.mk _ ((CyclicPart.ofFun _).minor _)
          exact ((congrArg (Quotient.mk _) (CyclicPart.ofFun_minor _ _)).trans
            (congrArg (Quotient.mk _) (congrArg CyclicPart.ofFun (funext fun z => by
              dsimp only [cyclicTriInterp, Function.comp_apply, cyclicEProj]
              split_ifs <;> rfl)))).symm
        · have hf1 : (t 1).1.fst.val = m := by rw [hE]
          have hs1 : (t 1).1.snd.val = n + 1 := by rw [hE]; rfl
          change mk3 (t 1).1.fst.val (t 1).1.snd.val = Quotient.mk _ ((CyclicPart.ofFun _).minor _)
          rw [hf1, hs1]
          exact ((congrArg (Quotient.mk _) (CyclicPart.ofFun_minor _ _)).trans
            (congrArg (Quotient.mk _) (congrArg CyclicPart.ofFun (funext fun z => by
              dsimp only [cyclicTriInterp, Function.comp_apply, cyclicEProj]
              split_ifs <;> first | rfl | (exfalso; omega))))).symm

/-- Claim 1 (§6.5.1): `globalStruct cyclicGridInterp` is finitely equivalent to `gridStruct`. -/
theorem cyclicGridInterp_finitelyEquivalent :
    FinitelyEquivalent (globalStruct cyclicGridInterp) gridStruct := by
  intro J
  constructor
  · rintro ⟨F⟩
    refine ⟨⟨fun v => ⟨⟨allCyclicCard (F.toFun v).1 ⟨0, by decide⟩ + 1, Nat.succ_pos _⟩,
        ⟨allCyclicCard (F.toFun v).1 ⟨1, by decide⟩ + 1, Nat.succ_pos _⟩⟩, ?_⟩⟩
    intro R t ht
    obtain ⟨w, hw, hproj⟩ := F.map_rel R t ht
    cases R with
    | O =>
      dsimp only [cyclicGridInterp] at w hw hproj
      have h0 : (F.toFun (t 0)).1 = w := by
        have := hproj 0; rwa [allCyclicMinion.minor_id] at this
      change GridPt.mk ⟨allCyclicCard (n := 3) (F.toFun (t 0)).1 ⟨0, by decide⟩ + 1, _⟩
        ⟨allCyclicCard (n := 3) (F.toFun (t 0)).1 ⟨1, by decide⟩ + 1, _⟩ = ⟨1, 1⟩
      rw [h0]
      exact congrArg₂ GridPt.mk
        (PNat.eq (by have := hw.1; change allCyclicCard (n := 3) w ⟨0, by decide⟩ + 1 = 1; omega))
        (PNat.eq (by have := hw.2; change allCyclicCard (n := 3) w ⟨1, by decide⟩ + 1 = 1; omega))
    | E1 =>
      dsimp only [cyclicGridInterp] at w hw hproj
      have ht0 : (F.toFun (t 0)).1 = allCyclicMinion.minor w
          (cyclicEProj ⟨0, by decide⟩ ⟨0, by decide⟩) := hproj ⟨0, by decide⟩
      have ht1 : (F.toFun (t 1)).1 = allCyclicMinion.minor w
          (cyclicEProj ⟨0, by decide⟩ ⟨1, by decide⟩) := hproj ⟨1, by decide⟩
      have hx0 : allCyclicCard (n := 3) (F.toFun (t 0)).1 ⟨0, by decide⟩ =
          allCyclicCard (n := 4) w ⟨0, by decide⟩ := by
        rw [ht0, allCyclicCard_minor, Finset.sum_filter, sum_fin_pnat4]; simp [cyclicEProj]
      have hy0 : allCyclicCard (n := 3) (F.toFun (t 0)).1 ⟨1, by decide⟩ =
          allCyclicCard (n := 4) w ⟨1, by decide⟩ := by
        rw [ht0, allCyclicCard_minor, Finset.sum_filter, sum_fin_pnat4]; simp [cyclicEProj]
      have hx1 : allCyclicCard (n := 3) (F.toFun (t 1)).1 ⟨0, by decide⟩ =
          allCyclicCard (n := 4) w ⟨0, by decide⟩ + allCyclicCard (n := 4) w ⟨2, by decide⟩ := by
        rw [ht1, allCyclicCard_minor, Finset.sum_filter, sum_fin_pnat4]; simp [cyclicEProj]
      have hy1 : allCyclicCard (n := 3) (F.toFun (t 1)).1 ⟨1, by decide⟩ =
          allCyclicCard (n := 4) w ⟨1, by decide⟩ := by
        rw [ht1, allCyclicCard_minor, Finset.sum_filter, sum_fin_pnat4]; simp [cyclicEProj]
      have hw1 : allCyclicCard (n := 4) w ⟨2, by decide⟩ = 1 := hw
      change GridPt.mk ⟨allCyclicCard (n := 3) (F.toFun (t 1)).1 ⟨0, by decide⟩ + 1, _⟩
        ⟨allCyclicCard (n := 3) (F.toFun (t 1)).1 ⟨1, by decide⟩ + 1, _⟩ =
        ⟨⟨allCyclicCard (n := 3) (F.toFun (t 0)).1 ⟨0, by decide⟩ + 1, _⟩ + 1,
         ⟨allCyclicCard (n := 3) (F.toFun (t 0)).1 ⟨1, by decide⟩ + 1, _⟩⟩
      exact congrArg₂ GridPt.mk
        (PNat.eq (by
          change allCyclicCard (n := 3) (F.toFun (t 1)).1 ⟨0, by decide⟩ + 1 =
            (allCyclicCard (n := 3) (F.toFun (t 0)).1 ⟨0, by decide⟩ + 1) + 1
          omega))
        (PNat.eq (by
          change allCyclicCard (n := 3) (F.toFun (t 1)).1 ⟨1, by decide⟩ + 1 =
            allCyclicCard (n := 3) (F.toFun (t 0)).1 ⟨1, by decide⟩ + 1
          omega))
    | E2 =>
      dsimp only [cyclicGridInterp] at w hw hproj
      have ht0 : (F.toFun (t 0)).1 = allCyclicMinion.minor w
          (cyclicEProj ⟨1, by decide⟩ ⟨0, by decide⟩) := hproj ⟨0, by decide⟩
      have ht1 : (F.toFun (t 1)).1 = allCyclicMinion.minor w
          (cyclicEProj ⟨1, by decide⟩ ⟨1, by decide⟩) := hproj ⟨1, by decide⟩
      have hx0 : allCyclicCard (n := 3) (F.toFun (t 0)).1 ⟨0, by decide⟩ =
          allCyclicCard (n := 4) w ⟨0, by decide⟩ := by
        rw [ht0, allCyclicCard_minor, Finset.sum_filter, sum_fin_pnat4]; simp [cyclicEProj]
      have hy0 : allCyclicCard (n := 3) (F.toFun (t 0)).1 ⟨1, by decide⟩ =
          allCyclicCard (n := 4) w ⟨1, by decide⟩ := by
        rw [ht0, allCyclicCard_minor, Finset.sum_filter, sum_fin_pnat4]; simp [cyclicEProj]
      have hx1 : allCyclicCard (n := 3) (F.toFun (t 1)).1 ⟨0, by decide⟩ =
          allCyclicCard (n := 4) w ⟨0, by decide⟩ := by
        rw [ht1, allCyclicCard_minor, Finset.sum_filter, sum_fin_pnat4]; simp [cyclicEProj]
      have hy1 : allCyclicCard (n := 3) (F.toFun (t 1)).1 ⟨1, by decide⟩ =
          allCyclicCard (n := 4) w ⟨1, by decide⟩ + allCyclicCard (n := 4) w ⟨2, by decide⟩ := by
        rw [ht1, allCyclicCard_minor, Finset.sum_filter, sum_fin_pnat4]; simp [cyclicEProj]
      have hw1 : allCyclicCard (n := 4) w ⟨2, by decide⟩ = 1 := hw
      change GridPt.mk ⟨allCyclicCard (n := 3) (F.toFun (t 1)).1 ⟨0, by decide⟩ + 1, _⟩
        ⟨allCyclicCard (n := 3) (F.toFun (t 1)).1 ⟨1, by decide⟩ + 1, _⟩ =
        ⟨⟨allCyclicCard (n := 3) (F.toFun (t 0)).1 ⟨0, by decide⟩ + 1, _⟩,
         ⟨allCyclicCard (n := 3) (F.toFun (t 0)).1 ⟨1, by decide⟩ + 1, _⟩ + 1⟩
      exact congrArg₂ GridPt.mk
        (PNat.eq (by
          change allCyclicCard (n := 3) (F.toFun (t 1)).1 ⟨0, by decide⟩ + 1 =
            allCyclicCard (n := 3) (F.toFun (t 0)).1 ⟨0, by decide⟩ + 1
          omega))
        (PNat.eq (by
          change allCyclicCard (n := 3) (F.toFun (t 1)).1 ⟨1, by decide⟩ + 1 =
            (allCyclicCard (n := 3) (F.toFun (t 0)).1 ⟨1, by decide⟩ + 1) + 1
          omega))
  · rintro ⟨H⟩
    let M := Finset.univ.sup fun v : Fin J.size =>
      (H.toFun v).fst.val + (H.toFun v).snd.val
    obtain ⟨p, hpGe, hp⟩ := Nat.exists_infinite_primes M
    let q : PrimeIdx := ⟨p, hp⟩
    obtain ⟨_, ⟨G⟩⟩ := cyclicTriInterp_summand_homEquiv q
    let toTri : Fin J.size → (triangleStruct ⟨p + 2, by omega⟩).Dom := fun v =>
      ⟨H.toFun v, by
        have hle : (H.toFun v).fst.val + (H.toFun v).snd.val ≤ M :=
          Finset.le_sup (f := fun v : Fin J.size => (H.toFun v).fst.val + (H.toFun v).snd.val)
            (Finset.mem_univ v)
        have hMp : M ≤ p := hpGe
        change (H.toFun v).fst.val + (H.toFun v).snd.val ≤ p + 2
        omega⟩
    refine ⟨⟨fun v => ⟨⟨q, (G.toFun (toTri v)).1⟩, trivial⟩, ?_⟩⟩
    intro R t ht
    cases R with
    | O =>
      have hO : (H.toFun (t 0)) = ⟨1, 1⟩ := H.map_rel .O t ht
      obtain ⟨w, hw, hproj⟩ := G.map_rel .O (fun i => toTri (t i)) hO
      exact ⟨⟨q, w⟩, hw, fun i => Sigma.ext rfl (heq_of_eq (hproj i))⟩
    | E1 =>
      have hE : (H.toFun (t 1)) = ⟨(H.toFun (t 0)).fst + 1, (H.toFun (t 0)).snd⟩ :=
        H.map_rel .E1 t ht
      obtain ⟨w, hw, hproj⟩ := G.map_rel .E1 (fun i => toTri (t i)) hE
      exact ⟨⟨q, w⟩, hw, fun i => Sigma.ext rfl (heq_of_eq (hproj i))⟩
    | E2 =>
      have hE : (H.toFun (t 1)) = ⟨(H.toFun (t 0)).fst, (H.toFun (t 0)).snd + 1⟩ :=
        H.map_rel .E2 t ht
      obtain ⟨w, hw, hproj⟩ := G.map_rel .E2 (fun i => toTri (t i)) hE
      exact ⟨⟨q, w⟩, hw, fun i => Sigma.ext rfl (heq_of_eq (hproj i))⟩

end CyclicMinions

end Papers.arxiv_2504_04639
