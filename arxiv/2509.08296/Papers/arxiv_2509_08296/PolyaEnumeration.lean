module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kassahun H. Betre, Nathan Lewis, "Dynamical
   Quantum Multigraphs", arXiv:2509.08296 (v1), https://arxiv.org/abs/2509.08296. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.GroupAction.WeightedBurnside
public import TauCeti.GroupTheory.Perm.Partition

/-!
# Pólya–Redfield Cycle Index and Two-Color Orbit Enumeration

Self-contained Pólya–Redfield enumeration theory for a finite group `G` acting on a finite domain
`X` and colorings `X → Y` under Mathlib's `arrowAction`, supporting the unlabeled free-theory
cycle-index formulas in Section 4.1 (Eqs. 863 and 867) of `arXiv:2509.08296v1`.
-/

public section

namespace Papers.arxiv_2509_08296

section CycleIndex

private lemma algebraMap_inv_card_mul_cast (G : Type*) [Group G] [Fintype G]
    {R : Type*} [CommRing R] [Algebra ℚ R] :
    algebraMap ℚ R (Fintype.card G : ℚ)⁻¹ * (Fintype.card G : R) = 1 := by
  have hq : (Fintype.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [← map_natCast (algebraMap ℚ R), ← map_mul, inv_mul_cancel₀ hq, map_one]

/-- The cycle index polynomial $Z(G, X; s)$ of a finite group `G` acting on a finite type `X`,
evaluated at a $1$-indexed sequence `s : ℕ → R` in a commutative `ℚ`-algebra `R`:
$$Z(G, X; s) = \frac{1}{|G|} \sum_{g \in G} \prod_{k \in \rho(g)} s_k,$$
where $\rho(g)$ is the full cycle-type partition `(MulAction.toPerm g : Equiv.Perm X).fullCycleType`
(counting each fixed point as a $1$-cycle). -/
noncomputable def cycleIndex (G X : Type*) [Group G] [Fintype G] [MulAction G X] [Fintype X]
    {R : Type*} [CommRing R] [Algebra ℚ R] (s : ℕ → R) : R :=
  let _ := Classical.decEq X
  algebraMap ℚ R (Fintype.card G : ℚ)⁻¹ *
    ∑ g : G, (((MulAction.toPerm g : Equiv.Perm X).fullCycleType).map s).prod

/-- Explicit permutation-sum expansion of `cycleIndex` for any `[DecidableEq X]`. -/
theorem cycleIndex_def (G X : Type*) [Group G] [Fintype G] [MulAction G X] [Fintype X]
    [DecidableEq X] {R : Type*} [CommRing R] [Algebra ℚ R] (s : ℕ → R) :
    cycleIndex G X s =
      algebraMap ℚ R (Fintype.card G : ℚ)⁻¹ *
        ∑ g : G, (((MulAction.toPerm g : Equiv.Perm X).fullCycleType).map s).prod := by
  unfold cycleIndex
  dsimp only
  refine congrArg _ (Finset.sum_congr rfl fun g _ ↦ ?_)
  exact congrArg
    (fun d : DecidableEq X ↦
      ((@Equiv.Perm.fullCycleType X _ d (MulAction.toPerm g)).map s).prod)
    (Subsingleton.elim (Classical.decEq X) ‹DecidableEq X›)

end CycleIndex

section CycleProduct

private lemma prod_comp_inv_smul {G X Y M : Type*} [Group G] [MulAction G X] [Fintype X]
    [CommMonoid M] (w : Y → M) (g : G) (f : X → Y) :
    (∏ x : X, w (f (g⁻¹ • x))) = ∏ x : X, w (f x) :=
  Equiv.prod_comp (MulAction.toPerm g⁻¹) (fun x ↦ w (f x))

/-- Under Mathlib's coloring action `arrowAction : MulAction G (X → Y)` (`(g • f) x = f (g⁻¹ • x)`),
the multiplicative coloring weight `f ↦ ∏ x : X, w (f x)` is `G`-orbit-invariant. -/
theorem prod_weight_arrowAction_eq {G X Y M : Type*} [Group G] [MulAction G X] [Fintype X]
    [CommMonoid M] (w : Y → M) :
    let _ : MulAction G (X → Y) := arrowAction
    ∀ (g : G) (f : X → Y), (∏ x : X, w ((g • f) x)) = ∏ x : X, w (f x) := by
  dsimp only
  exact fun g f ↦ prod_comp_inv_smul w g f

private lemma apply_pow_eq_of_fixed {X Y : Type*} (σ : Equiv.Perm X) {f : X → Y}
    (hf : ∀ x : X, f (σ x) = f x) :
    ∀ (n : ℕ) (x : X), f ((σ ^ n) x) = f x
  | 0, _ => rfl
  | n + 1, x => by
    rw [pow_succ', Equiv.Perm.mul_apply, hf, apply_pow_eq_of_fixed σ hf n x]

private lemma apply_zpow_eq_of_fixed {X Y : Type*} (σ : Equiv.Perm X) {f : X → Y}
    (hf : ∀ x : X, f (σ x) = f x) (n : ℤ) (x : X) :
    f ((σ ^ n) x) = f x := by
  cases n with
  | ofNat k => exact apply_pow_eq_of_fixed σ hf k x
  | negSucc k =>
    change f (((σ ^ (k + 1))⁻¹) x) = f x
    have h := apply_pow_eq_of_fixed σ hf (k + 1) (((σ ^ (k + 1))⁻¹) x)
    simpa using h.symm

private def fixedColoringEquivOrbitQuotient {X Y : Type*} (σ : Equiv.Perm X) :
    {f : X → Y // ∀ x : X, f (σ x) = f x} ≃
      (MulAction.orbitRel.Quotient (Subgroup.zpowers σ) X → Y) where
  toFun f := Quotient.lift f.1 fun x₁ x₂ h ↦ by
    change (MulAction.orbitRel (Subgroup.zpowers σ) X) x₁ x₂ at h
    rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff] at h
    rcases h with ⟨⟨g, hg⟩, rfl⟩
    rcases Subgroup.mem_zpowers_iff.mp hg with ⟨n, rfl⟩
    exact apply_zpow_eq_of_fixed σ f.2 n x₂
  invFun g :=
    ⟨fun x ↦ g (Quotient.mk'' x), fun x ↦
      congrArg g (Quotient.sound' (by
        rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
        exact ⟨⟨σ, Subgroup.mem_zpowers σ⟩, rfl⟩))⟩
  left_inv _ := Subtype.ext (funext fun _ ↦ rfl)
  right_inv g := funext fun q ↦ Quotient.inductionOn' q fun _ ↦ rfl

/-- Cycle-product fixed-point identity: for any permutation `σ : Equiv.Perm X`, finite palette `Y`,
and weight `w : Y → S` in a commutative semiring `S`, the sum of `∏ x : X, w (f x)` over
`σ`-invariant colorings `f : X → Y` equals the product over full cycle lengths `k ∈ σ.fullCycleType`
of `∑ y : Y, w y ^ k`. -/
theorem finsum_fixed_prod_weight {X Y S : Type*} [Fintype X] [DecidableEq X] [Fintype Y]
    [CommSemiring S] (σ : Equiv.Perm X) (w : Y → S) :
    (∑ᶠ f : {f : X → Y // ∀ x : X, f (σ x) = f x}, ∏ x : X, w (f.1 x)) =
      (σ.fullCycleType.map (fun k ↦ ∑ y : Y, w y ^ k)).prod := by
  classical
  let Q := MulAction.orbitRel.Quotient (Subgroup.zpowers σ) X
  rw [finsum_eq_sum_of_fintype,
    Fintype.sum_equiv (fixedColoringEquivOrbitQuotient σ)
      (fun f ↦ ∏ x : X, w (f.1 x))
      (fun g : Q → Y ↦ ∏ x : X, w (g (Quotient.mk'' x)))
      (fun _ ↦ rfl)]
  have hprod : ∀ g : Q → Y,
      (∏ x : X, w (g (Quotient.mk'' x))) = ∏ ω : Q, w (g ω) ^ Nat.card ω.orbit := by
    intro g
    rw [← Finset.prod_fiberwise_of_maps_to (g := fun x : X ↦ (Quotient.mk'' x : Q))
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.prod_congr rfl fun ω _ ↦ ?_
    have hconst : ∀ x ∈ Finset.univ.filter (fun x : X ↦ (Quotient.mk'' x : Q) = ω),
        w (g (Quotient.mk'' x)) = w (g ω) :=
      fun x hx ↦ congrArg (w ∘ g) (Finset.mem_filter.mp hx).2
    rw [Finset.prod_congr rfl hconst, Finset.prod_const]
    congr 1
    rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
    refine Fintype.card_congr (Equiv.subtypeEquivRight fun x ↦ ?_)
    rw [Finset.mem_filter, and_iff_right (Finset.mem_univ x),
      ← MulAction.orbitRel.Quotient.mem_orbit]
  simp_rw [hprod]
  rw [← Fintype.prod_sum (f := fun (ω : Q) (y : Y) ↦ w y ^ Nat.card ω.orbit),
    Equiv.Perm.fullCycleType_eq_map_card_orbit (σ := σ), Multiset.map_map]
  rfl

private lemma arrowAction_fixed_iff {G X Y : Type*} [Group G] [MulAction G X] (g : G) (f : X → Y) :
    let _ : MulAction G (X → Y) := arrowAction
    g • f = f ↔ ∀ x : X, f ((MulAction.toPerm g : Equiv.Perm X) x) = f x := by
  dsimp only
  let _ : MulAction G (X → Y) := arrowAction
  constructor
  · intro hf x
    have h := congrFun hf (g • x)
    change f (g⁻¹ • (g • x)) = f (g • x) at h
    rw [inv_smul_smul] at h
    exact h.symm
  · intro hf
    funext x
    have h := hf (g⁻¹ • x)
    change f (g • (g⁻¹ • x)) = f (g⁻¹ • x) at h
    rw [smul_inv_smul] at h
    exact h.symm

/-- Fixed-point product-weight sum for `g : G` acting on `X → Y` via `arrowAction`. -/
theorem finsum_fixedBy_arrowAction_prod_weight {G X Y S : Type*} [Group G] [MulAction G X]
    [Fintype X] [DecidableEq X] [Fintype Y] [CommSemiring S] (g : G) (w : Y → S) :
    let _ : MulAction G (X → Y) := arrowAction
    (∑ᶠ f : MulAction.fixedBy (X → Y) g, ∏ x : X, w (f.1 x)) =
      (((MulAction.toPerm g : Equiv.Perm X).fullCycleType).map
        (fun k ↦ ∑ y : Y, w y ^ k)).prod := by
  dsimp only
  classical
  let _ : MulAction G (X → Y) := arrowAction
  rw [← finsum_fixed_prod_weight (MulAction.toPerm g : Equiv.Perm X) w,
    finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  exact Fintype.sum_equiv
    (Equiv.subtypeEquivRight fun f ↦ (MulAction.mem_fixedBy.trans (arrowAction_fixed_iff g f)))
    (fun f ↦ ∏ x : X, w (f.1 x)) (fun f ↦ ∏ x : X, w (f.1 x)) (fun _ ↦ rfl)

end CycleProduct

section PolyaEnumeration

/-- Pólya–Redfield Enumeration Theorem (commutative semiring form): multiplying the sum of
multiplicative coloring weights over `G`-orbits in `X → Y` by `Fintype.card G` yields
`∑ g : G, ((toPerm g).fullCycleType.map (fun k ↦ ∑ y, w y ^ k)).prod`. -/
theorem card_nsmul_finsum_orbitWeight_prod_eq_sum (G X Y : Type*) [Group G] [Fintype G]
    [MulAction G X] [Fintype X] [DecidableEq X] [Fintype Y] {S : Type*} [CommSemiring S]
    (w : Y → S) :
    let _ : MulAction G (X → Y) := arrowAction
    Fintype.card G •
      (∑ᶠ ω : MulAction.orbitRel.Quotient G (X → Y),
        MulAction.orbitWeight (fun f : X → Y ↦ ∏ x : X, w (f x))
          (prod_weight_arrowAction_eq w) ω) =
      ∑ g : G,
        (((MulAction.toPerm g : Equiv.Perm X).fullCycleType).map
          (fun k ↦ ∑ y : Y, w y ^ k)).prod := by
  dsimp only
  let _ : MulAction G (X → Y) := arrowAction
  rw [← Nat.card_eq_fintype_card,
    MulAction.finsum_card_nsmul_sum_orbitWeight (fun f : X → Y ↦ ∏ x : X, w (f x))
      (prod_weight_arrowAction_eq w),
    finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  have hfg := finsum_fixedBy_arrowAction_prod_weight (X := X) g w
  dsimp only at hfg
  exact hfg

/-- Pólya–Redfield Enumeration Theorem (`ℚ`-algebra form): the total multiplicative orbit weight
over `G`-orbits of colorings `X → Y` equals `cycleIndex G X (fun k ↦ ∑ y : Y, w y ^ k)`. -/
theorem polya_enumeration (G X Y : Type*) [Group G] [Fintype G] [MulAction G X] [Fintype X]
    [Fintype Y] {R : Type*} [CommRing R] [Algebra ℚ R] (w : Y → R) :
    let _ : MulAction G (X → Y) := arrowAction
    (∑ᶠ ω : MulAction.orbitRel.Quotient G (X → Y),
      MulAction.orbitWeight (fun f : X → Y ↦ ∏ x : X, w (f x))
        (prod_weight_arrowAction_eq w) ω) =
      cycleIndex G X (fun k ↦ ∑ y : Y, w y ^ k) := by
  dsimp only
  classical
  let _ : MulAction G (X → Y) := arrowAction
  have h := card_nsmul_finsum_orbitWeight_prod_eq_sum G X Y w
  dsimp only at h
  rw [cycleIndex_def, ← h, nsmul_eq_mul, ← mul_assoc, algebraMap_inv_card_mul_cast G, one_mul]

/-- Under `arrowAction : MulAction G (X → Bool)`, the `true`-support cardinality
`(Finset.univ.filter fun a ↦ f a = true).card` is `G`-orbit-invariant. -/
theorem card_filter_true_arrowAction_eq {G X : Type*} [Group G] [MulAction G X] [Fintype X] :
    let _ : MulAction G (X → Bool) := arrowAction
    ∀ (g : G) (f : X → Bool),
      (Finset.univ.filter fun a : X ↦ (g • f) a = true).card =
        (Finset.univ.filter fun a : X ↦ f a = true).card := by
  dsimp only
  let _ : MulAction G (X → Bool) := arrowAction
  intro g f
  refine Finset.card_bij (fun a _ ↦ g⁻¹ • a)
    (fun a ha ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩)
    (fun a₁ _ a₂ _ h ↦ (MulAction.injective g⁻¹) h)
    (fun b hb ↦ ⟨g • b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      change f (g⁻¹ • (g • b)) = true
      rw [inv_smul_smul]
      exact (Finset.mem_filter.mp hb).2⟩, inv_smul_smul g b⟩)

/-- Under `arrowAction : MulAction G (X → Bool)`, the monomial weight
`x ^ (Finset.univ.filter fun a ↦ f a = true).card` is `G`-orbit-invariant in any monoid `M`. -/
theorem pow_card_filter_true_arrowAction_eq {G X M : Type*} [Group G] [MulAction G X] [Fintype X]
    [Monoid M] (x : M) :
    let _ : MulAction G (X → Bool) := arrowAction
    ∀ (g : G) (f : X → Bool),
      x ^ (Finset.univ.filter fun a : X ↦ (g • f) a = true).card =
        x ^ (Finset.univ.filter fun a : X ↦ f a = true).card := by
  dsimp only
  exact fun g f ↦ congrArg (x ^ ·) (card_filter_true_arrowAction_eq g f)

/-- Two-color Pólya enumeration (`Bool` orbit-sum form): summing `x ^ |f⁻¹(true)|` across
`G`-orbits of `2`-colorings `f : X → Bool` in any commutative `ℚ`-algebra `R` yields
`cycleIndex G X (fun k ↦ 1 + x ^ k)`. -/
theorem polya_enumeration_bool (G X : Type*) [Group G] [Fintype G] [MulAction G X] [Fintype X]
    {R : Type*} [CommRing R] [Algebra ℚ R] (x : R) :
    let _ : MulAction G (X → Bool) := arrowAction
    (∑ᶠ ω : MulAction.orbitRel.Quotient G (X → Bool),
      MulAction.orbitWeight
        (fun f : X → Bool ↦ x ^ (Finset.univ.filter fun a : X ↦ f a = true).card)
        (pow_card_filter_true_arrowAction_eq x) ω) =
      cycleIndex G X (fun k ↦ 1 + x ^ k) := by
  dsimp only
  let _ : MulAction G (X → Bool) := arrowAction
  let w : Bool → R := fun b ↦ if b = true then x else 1
  have hprod : ∀ f : X → Bool,
      (∏ a : X, w (f a)) = x ^ (Finset.univ.filter fun a : X ↦ f a = true).card := by
    intro f
    simp only [w, Finset.prod_ite, Finset.prod_const, one_pow, mul_one]
  have horb : ∀ ω : MulAction.orbitRel.Quotient G (X → Bool),
      MulAction.orbitWeight
        (fun f : X → Bool ↦ x ^ (Finset.univ.filter fun a : X ↦ f a = true).card)
        (pow_card_filter_true_arrowAction_eq x) ω =
      MulAction.orbitWeight (fun f : X → Bool ↦ ∏ a : X, w (f a))
        (prod_weight_arrowAction_eq w) ω :=
    fun ω ↦ Quotient.inductionOn' ω fun f ↦ (hprod f).symm
  have hsum : (fun k : ℕ ↦ ∑ b : Bool, w b ^ k) = fun k : ℕ ↦ 1 + x ^ k := by
    funext k
    simp [w, add_comm]
  have hp := polya_enumeration G X Bool w
  dsimp only at hp
  simp_rw [horb]
  rw [hp, hsum]

/-- Two-color Pólya enumeration (size-grouped generating polynomial form): grouping `G`-orbits
of `2`-colorings `f : X → Bool` by their `true`-cardinality `m ∈ {0, ..., Fintype.card X}` gives
`∑_{m=0}^{|X|} |{ω ∈ (X → Bool)/G | |ω| = m}| * x^m = Z(G, X; k ↦ 1 + x^k)`. -/
theorem sum_range_natCard_bool_orbit_eq_cycleIndex (G X : Type*) [Group G] [Fintype G]
    [MulAction G X] [Fintype X] {R : Type*} [CommRing R] [Algebra ℚ R] (x : R) :
    let _ : MulAction G (X → Bool) := arrowAction
    (∑ m ∈ Finset.range (Fintype.card X + 1),
      (Nat.card {ω : MulAction.orbitRel.Quotient G (X → Bool) //
        MulAction.orbitWeight (fun f : X → Bool ↦ (Finset.univ.filter fun a : X ↦ f a = true).card)
          card_filter_true_arrowAction_eq ω = m} : R) * x ^ m) =
      cycleIndex G X (fun k ↦ 1 + x ^ k) := by
  dsimp only
  classical
  let _ : MulAction G (X → Bool) := arrowAction
  let Q := MulAction.orbitRel.Quotient G (X → Bool)
  let sz : Q → ℕ :=
    MulAction.orbitWeight (fun f : X → Bool ↦ (Finset.univ.filter fun a : X ↦ f a = true).card)
      card_filter_true_arrowAction_eq
  have hmaps : ∀ ω ∈ (Finset.univ : Finset Q), sz ω ∈ Finset.range (Fintype.card X + 1) := by
    intro ω _
    refine Quotient.inductionOn' ω fun f ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le ?_)
    exact Finset.card_le_univ _
  have hpow : ∀ ω : Q,
      x ^ sz ω =
        MulAction.orbitWeight
          (fun f : X → Bool ↦ x ^ (Finset.univ.filter fun a : X ↦ f a = true).card)
          (pow_card_filter_true_arrowAction_eq x) ω :=
    fun ω ↦ Quotient.inductionOn' ω fun _ ↦ rfl
  have hp := polya_enumeration_bool G X x
  dsimp only at hp
  rw [← hp, finsum_eq_sum_of_fintype]
  simp_rw [← hpow]
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hfib : ∀ ω ∈ Finset.univ.filter (fun ω : Q ↦ sz ω = m), x ^ sz ω = x ^ m :=
    fun ω hω ↦ congrArg (x ^ ·) (Finset.mem_filter.mp hω).2
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, nsmul_eq_mul]
  congr 1
  rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
  refine congrArg Nat.cast (Fintype.card_congr (Equiv.subtypeEquivRight fun ω ↦ ?_))
  simp [sz]

end PolyaEnumeration

end Papers.arxiv_2509_08296
