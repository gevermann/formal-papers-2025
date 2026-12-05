module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Reis, "Iterating additive polynomials
   over finite fields", arXiv:2502.19141, https://arxiv.org/abs/2502.19141, DOI:
   https://doi.org/10.1017/S0013091525000173. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Endomorphism.AscentDescent
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Linear Dynamics of Finite-Space Endomorphisms

This module formalizes the linear-algebraic Fitting decomposition underlying the periodic-point
structure of linear maps on finite spaces, proving all results under standard Lean axioms.

Given a linear endomorphism $T \in \mathrm{End}_F(V)$, we define:

- `eventuallyZeroSubmodule T`: the $T$-invariant submodule
  $W_0 = \bigcup_{t \ge 0} \ker(T^t)$ of eventually zero vectors;
- `periodicSubmodule T`: the $T$-invariant submodule $W_1 = \mathrm{Per}(T)$ of periodic points.

On a finite $R$-module $V$ over a ring $R$, finite ascent and descent from
`PaperLib.LinearAlgebra.Endomorphism.AscentDescent` identify $W_0$ with $\ker(T^d)$ and $W_1$
with $\mathrm{im}(T^d)$ at the stabilized ascent index $d = \mathrm{toNat}(\mathrm{asc}(T))$,
prove that $T$ restricts to a linear automorphism on $W_1$ (and that $W_1$ is maximal among
$T$-invariant submodules on which $T$ is injective), establish the complementary splitting
$V = W_0 \oplus W_1$, and deduce the cardinality identity $|W_1| \cdot |W_0| = |V|$ and division
formula $|\mathrm{Per}(T)| = |V| / |W_0|$.
-/

@[expose] public section

namespace Papers.arxiv_2502_19141

section EventuallyZero

variable {F V : Type*} [Semiring F] [AddCommMonoid V] [Module F V]

/-- The $F$-submodule of vectors annihilated by some iterate $T^t$ of
$T \in \mathrm{End}_F(V)$. -/
def eventuallyZeroSubmodule (T : Module.End F V) : Submodule F V where
  carrier := {v : V | ∃ t : ℕ, (T ^ t) v = 0}
  zero_mem' := ⟨0, map_zero _⟩
  add_mem' {u v} := by
    rintro ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩
    refine ⟨max t₁ t₂, ?_⟩
    have hu : (T ^ max t₁ t₂) u = 0 :=
      LinearMap.mem_ker.mp (LinearMap.ker_pow_mono T (le_max_left t₁ t₂) ht₁)
    have hv : (T ^ max t₁ t₂) v = 0 :=
      LinearMap.mem_ker.mp (LinearMap.ker_pow_mono T (le_max_right t₁ t₂) ht₂)
    rw [map_add, hu, hv, add_zero]
  smul_mem' c {v} := by
    rintro ⟨t, ht⟩
    exact ⟨t, by rw [map_smul, ht, smul_zero]⟩

/-- Definitional characterization of the carrier of `eventuallyZeroSubmodule`. -/
theorem eventuallyZeroSubmodule_def (T : Module.End F V) :
    (eventuallyZeroSubmodule T : Set V) = {v : V | ∃ t : ℕ, (T ^ t) v = 0} := rfl

/-- Membership characterization for `eventuallyZeroSubmodule`. -/
@[simp, grind =]
theorem mem_eventuallyZeroSubmodule {T : Module.End F V} {v : V} :
    v ∈ eventuallyZeroSubmodule T ↔ ∃ t : ℕ, (T ^ t) v = 0 := Iff.rfl

/-- The eventually zero submodule `eventuallyZeroSubmodule T` is $T$-invariant. -/
theorem mapsTo_eventuallyZeroSubmodule (T : Module.End F V) :
    Set.MapsTo T (eventuallyZeroSubmodule T) (eventuallyZeroSubmodule T) := by
  rintro v ⟨t, ht⟩
  exact ⟨t, T.mapsTo_ker_pow t ht⟩

/-- Every power kernel $\ker(T^t)$ is contained in `eventuallyZeroSubmodule T`. -/
theorem ker_pow_le_eventuallyZeroSubmodule (T : Module.End F V) (t : ℕ) :
    LinearMap.ker (T ^ t) ≤ eventuallyZeroSubmodule T :=
  fun _ hv ↦ ⟨t, hv⟩

/-- `eventuallyZeroSubmodule T` is the supremum $\bigsqcup_{t \in \mathbb{N}} \ker(T^t)$. -/
theorem eventuallyZeroSubmodule_eq_iSup_ker_pow (T : Module.End F V) :
    eventuallyZeroSubmodule T = ⨆ t : ℕ, LinearMap.ker (T ^ t) := by
  refine le_antisymm (fun v ⟨t, ht⟩ ↦ ?_) (iSup_le (ker_pow_le_eventuallyZeroSubmodule T))
  exact Submodule.mem_iSup_of_mem t ht

/-- If $T$ has ascent at $p$, then `eventuallyZeroSubmodule T` coincides with $\ker(T^p)$. -/
theorem eventuallyZeroSubmodule_eq_ker_pow_of_hasAscentAt {T : Module.End F V} {p : ℕ}
    (hp : T.HasAscentAt p) :
    eventuallyZeroSubmodule T = LinearMap.ker (T ^ p) := by
  refine le_antisymm (fun v ⟨t, ht⟩ ↦ ?_) (ker_pow_le_eventuallyZeroSubmodule T p)
  rcases le_total t p with hle | hle
  · exact LinearMap.ker_pow_mono T hle ht
  · exact (hp.ker_pow_eq_of_le hle) ▸ ht

/-- If $T$ has finite ascent, `eventuallyZeroSubmodule T` stabilizes at `T.ascent.toNat`. -/
theorem eventuallyZeroSubmodule_eq_ker_pow_ascent_of_hasFiniteAscent {T : Module.End F V}
    (ha : T.HasFiniteAscent) :
    eventuallyZeroSubmodule T = LinearMap.ker (T ^ T.ascent.toNat) :=
  eventuallyZeroSubmodule_eq_ker_pow_of_hasAscentAt ha.hasAscentAt_toNat_ascent

end EventuallyZero

section Periodic

variable {F V : Type*} [Semiring F] [AddCommMonoid V] [Module F V]

/-- The $F$-submodule of periodic points of an endomorphism $T \in \mathrm{End}_F(V)$. -/
def periodicSubmodule (T : Module.End F V) : Submodule F V where
  carrier := {v : V | v ∈ Function.periodicPts T}
  zero_mem' := ⟨1, Nat.one_pos, map_zero T⟩
  add_mem' {u v} hu hv := by
    obtain ⟨m, hm, hmu⟩ := Function.mem_periodicPts.mp hu
    obtain ⟨n, hn, hnv⟩ := Function.mem_periodicPts.mp hv
    refine ⟨m * n, Nat.mul_pos hm hn, ?_⟩
    rw [Function.IsPeriodicPt, Function.IsFixedPt, ← pow_apply_eq_iterate, map_add,
      pow_apply_eq_iterate, pow_apply_eq_iterate, (hmu.mul_const n).eq, (hnv.const_mul m).eq]
  smul_mem' c {v} hv := by
    obtain ⟨n, hn, hnv⟩ := Function.mem_periodicPts.mp hv
    refine ⟨n, hn, ?_⟩
    rw [Function.IsPeriodicPt, Function.IsFixedPt, ← pow_apply_eq_iterate, map_smul,
      pow_apply_eq_iterate, hnv.eq]

/-- Definitional characterization of the carrier of `periodicSubmodule`. -/
theorem periodicSubmodule_def (T : Module.End F V) :
    (periodicSubmodule T : Set V) = Function.periodicPts T := rfl

/-- Membership characterization for `periodicSubmodule`. -/
@[simp, grind =]
theorem mem_periodicSubmodule {T : Module.End F V} {v : V} :
    v ∈ periodicSubmodule T ↔ v ∈ Function.periodicPts T := Iff.rfl

/-- The periodic submodule `periodicSubmodule T` is $T$-invariant. -/
theorem mapsTo_periodicSubmodule (T : Module.End F V) :
    Set.MapsTo T (periodicSubmodule T) (periodicSubmodule T) :=
  (Function.bijOn_periodicPts T).mapsTo

/-- Every periodic point of $T$ lies in $\mathrm{im}(T^k)$ for all $k \in \mathbb{N}$. -/
theorem periodicSubmodule_le_range_pow (T : Module.End F V) (k : ℕ) :
    periodicSubmodule T ≤ LinearMap.range (T ^ k) := by
  intro v hv
  obtain ⟨n, hn, hnv⟩ := Function.mem_periodicPts.mp hv
  have hk : k ≤ n * k := Nat.le_mul_of_pos_left k hn
  refine LinearMap.range_pow_antitone T hk ⟨v, ?_⟩
  rw [pow_apply_eq_iterate, (hnv.mul_const k).eq]

/-- The eventually zero and periodic submodules of $T$ are always disjoint. -/
theorem disjoint_eventuallyZeroSubmodule_periodicSubmodule (T : Module.End F V) :
    Disjoint (eventuallyZeroSubmodule T) (periodicSubmodule T) := by
  rw [Submodule.disjoint_def]
  rintro v ⟨t, ht⟩ hv
  obtain ⟨n, hn, hnv⟩ := Function.mem_periodicPts.mp hv
  have hle : t ≤ n * t := Nat.le_mul_of_pos_left t hn
  have h0 : (T ^ (n * t)) v = 0 := LinearMap.mem_ker.mp (LinearMap.ker_pow_mono T hle ht)
  rw [pow_apply_eq_iterate, (hnv.mul_const t).eq] at h0
  exact h0

end Periodic

section FiniteSpace

/-- Every linear endomorphism of a finite module has finite ascent. -/
theorem hasFiniteAscent_of_finite {F V : Type*} [Semiring F] [AddCommMonoid V]
    [Module F V] [Finite V] (T : Module.End F V) : T.HasFiniteAscent :=
  have : IsNoetherian F V := isNoetherian_of_finite F V
  Module.End.hasFiniteAscent_of_isNoetherian T

/-- Every linear endomorphism of a finite module has finite descent. -/
theorem hasFiniteDescent_of_finite {F V : Type*} [Semiring F] [AddCommMonoid V]
    [Module F V] [Finite V] (T : Module.End F V) : T.HasFiniteDescent :=
  have : IsArtinian F V := isArtinian_of_finite
  Module.End.hasFiniteDescent_of_isArtinian T

/-- On a finite $F$-module $V$, `eventuallyZeroSubmodule T` equals $\ker(T^{\mathrm{asc}(T)})$. -/
theorem eventuallyZeroSubmodule_eq_ker_pow_ascent {F V : Type*} [Semiring F] [AddCommMonoid V]
    [Module F V] [Finite V] (T : Module.End F V) :
    eventuallyZeroSubmodule T = LinearMap.ker (T ^ T.ascent.toNat) :=
  eventuallyZeroSubmodule_eq_ker_pow_ascent_of_hasFiniteAscent (hasFiniteAscent_of_finite T)

section RingFinite

variable {F V : Type*} [Ring F] [AddCommGroup V] [Module F V] [Finite V]

/-- On a finite $F$-module $V$ over a ring $F$, the periodic points of $T$ coincide with the
stabilized range $\mathrm{im}(T^{\mathrm{asc}(T)})$. -/
theorem periodicPts_eq_range_pow_ascent (T : Module.End F V) :
    Function.periodicPts T = (LinearMap.range (T ^ T.ascent.toNat) : Set V) := by
  ext v
  refine ⟨fun hv ↦ periodicSubmodule_le_range_pow T T.ascent.toNat hv, fun hv ↦ ?_⟩
  have ha : T.HasFiniteAscent := hasFiniteAscent_of_finite T
  have hd : T.HasFiniteDescent := hasFiniteDescent_of_finite T
  let e := Module.End.restrictRangePowAscentEquiv ha hd
  have hsemi : Function.Semiconj (Subtype.val : LinearMap.range (T ^ T.ascent.toNat) → V) e T :=
    fun x ↦ Module.End.coe_restrictRangePowAscentEquiv_apply ha hd x
  exact hsemi.mapsTo_periodicPts (e.injective.mem_periodicPts ⟨v, hv⟩)

/-- On a finite $F$-module $V$ over a ring $F$, `periodicSubmodule T` equals
$\mathrm{im}(T^{\mathrm{asc}(T)})$. -/
theorem periodicSubmodule_eq_range_pow_ascent (T : Module.End F V) :
    periodicSubmodule T = LinearMap.range (T ^ T.ascent.toNat) :=
  SetLike.coe_injective (periodicPts_eq_range_pow_ascent T)

/-- On a finite $F$-module $V$ over a ring $F$, $T$ restricts to an $F$-linear automorphism of
`periodicSubmodule T`. -/
noncomputable def restrictPeriodicEquiv (T : Module.End F V) :
    periodicSubmodule T ≃ₗ[F] periodicSubmodule T :=
  (LinearEquiv.ofEq _ _ (periodicSubmodule_eq_range_pow_ascent T)).trans
    ((Module.End.restrictRangePowAscentEquiv
      (hasFiniteAscent_of_finite T) (hasFiniteDescent_of_finite T)).trans
      (LinearEquiv.ofEq _ _ (periodicSubmodule_eq_range_pow_ascent T).symm))

/-- Definitional expansion of `restrictPeriodicEquiv`. -/
theorem restrictPeriodicEquiv_def (T : Module.End F V) :
    restrictPeriodicEquiv T =
      (LinearEquiv.ofEq _ _ (periodicSubmodule_eq_range_pow_ascent T)).trans
        ((Module.End.restrictRangePowAscentEquiv
          (hasFiniteAscent_of_finite T) (hasFiniteDescent_of_finite T)).trans
          (LinearEquiv.ofEq _ _ (periodicSubmodule_eq_range_pow_ascent T).symm)) := rfl

/-- Coercion of `restrictPeriodicEquiv T x` back to $V$ equals $T(x)$. -/
@[simp, grind =]
theorem coe_restrictPeriodicEquiv_apply (T : Module.End F V) (x : periodicSubmodule T) :
    (restrictPeriodicEquiv T x : V) = T x := rfl

/-- Maximality of `periodicSubmodule T`: any $T$-invariant submodule $W \le V$ on which $T$ is
injective is contained in `periodicSubmodule T`. -/
theorem le_periodicSubmodule_of_mapsTo_of_injOn (T : Module.End F V) {W : Submodule F V}
    (hmaps : Set.MapsTo T W W) (hinj : Set.InjOn T W) :
    W ≤ periodicSubmodule T := by
  intro v hv
  let r : W → W := fun x ↦ ⟨T x, hmaps x.2⟩
  have hrinj : Function.Injective r := fun x y hxy ↦
    Subtype.ext (hinj x.2 y.2 (congrArg Subtype.val hxy))
  have hsemi : Function.Semiconj (Subtype.val : W → V) r T := fun _ ↦ rfl
  exact hsemi.mapsTo_periodicPts (hrinj.mem_periodicPts ⟨v, hv⟩)

/-- **Fitting decomposition**: on a finite $F$-module $V$ over a ring $F$, $V$ is the direct sum
of `eventuallyZeroSubmodule T` and `periodicSubmodule T`. -/
theorem isCompl_eventuallyZeroSubmodule_periodicSubmodule (T : Module.End F V) :
    IsCompl (eventuallyZeroSubmodule T) (periodicSubmodule T) := by
  rw [eventuallyZeroSubmodule_eq_ker_pow_ascent, periodicSubmodule_eq_range_pow_ascent]
  exact Module.End.isCompl_ker_pow_toNat_ascent_range_pow_toNat_ascent
    (hasFiniteAscent_of_finite T) (hasFiniteDescent_of_finite T)

/-- Linear direct-sum equivalence
`(eventuallyZeroSubmodule T × periodicSubmodule T) ≃ₗ[F] V`. -/
noncomputable def fittingEquiv (T : Module.End F V) :
    (eventuallyZeroSubmodule T × periodicSubmodule T) ≃ₗ[F] V :=
  Submodule.prodEquivOfIsCompl _ _ (isCompl_eventuallyZeroSubmodule_periodicSubmodule T)

/-- Definitional expansion of `fittingEquiv`. -/
theorem fittingEquiv_def (T : Module.End F V) :
    fittingEquiv T =
      Submodule.prodEquivOfIsCompl _ _ (isCompl_eventuallyZeroSubmodule_periodicSubmodule T) :=
  rfl

/-- Evaluation of `fittingEquiv T` on a pair `(u, w)` equals `(u : V) + (w : V)`. -/
@[simp, grind =]
theorem fittingEquiv_apply (T : Module.End F V)
    (uw : eventuallyZeroSubmodule T × periodicSubmodule T) :
    fittingEquiv T uw = (uw.1 : V) + (uw.2 : V) := rfl

end RingFinite

end FiniteSpace

section Cardinality

variable {F V : Type*} [Semiring F] [AddCommMonoid V] [Module F V] [Finite V]

/-- `eventuallyZeroSubmodule T` has strictly positive finite cardinality. -/
theorem natCard_eventuallyZeroSubmodule_pos (T : Module.End F V) :
    0 < Nat.card (eventuallyZeroSubmodule T) :=
  have : Nonempty (eventuallyZeroSubmodule T) := ⟨0⟩
  Nat.card_pos

/-- `Function.periodicPts T` has strictly positive finite cardinality. -/
theorem natCard_periodicPts_pos (T : Module.End F V) :
    0 < Nat.card (Function.periodicPts T) :=
  have : Nonempty (Function.periodicPts T) := ⟨⟨0, (periodicSubmodule T).zero_mem⟩⟩
  Nat.card_pos

end Cardinality

section RingCardinality

variable {F V : Type*} [Ring F] [AddCommGroup V] [Module F V] [Finite V]

/-- **Cardinality product identity**: `#W₁ * #W₀ = #V` for the periodic and eventually zero
submodules of an endomorphism on a finite module $V$. -/
theorem natCard_periodicSubmodule_mul_eventuallyZeroSubmodule (T : Module.End F V) :
    Nat.card (periodicSubmodule T) * Nat.card (eventuallyZeroSubmodule T) = Nat.card V := by
  have hcard := Nat.card_congr (fittingEquiv T).toEquiv
  rw [Nat.card_prod, mul_comm] at hcard
  exact hcard

/-- The cardinality of `eventuallyZeroSubmodule T` divides `Nat.card V`. -/
theorem natCard_eventuallyZeroSubmodule_dvd (T : Module.End F V) :
    Nat.card (eventuallyZeroSubmodule T) ∣ Nat.card V :=
  ⟨Nat.card (periodicSubmodule T),
    by rw [mul_comm, natCard_periodicSubmodule_mul_eventuallyZeroSubmodule]⟩

/-- The cardinality of `Function.periodicPts T` divides `Nat.card V`. -/
theorem natCard_periodicPts_dvd (T : Module.End F V) :
    Nat.card (Function.periodicPts T) ∣ Nat.card V :=
  ⟨Nat.card (eventuallyZeroSubmodule T),
    (natCard_periodicSubmodule_mul_eventuallyZeroSubmodule T).symm⟩

/-- **Periodic-point count formula**:
`#(Function.periodicPts T) = #V / #(eventuallyZeroSubmodule T)`
for any linear endomorphism $T$ of a finite module $V$ over a ring $F$. -/
theorem natCard_periodicPts_eq_div (T : Module.End F V) :
    Nat.card (Function.periodicPts T) = Nat.card V / Nat.card (eventuallyZeroSubmodule T) := by
  rw [← natCard_periodicSubmodule_mul_eventuallyZeroSubmodule T,
    Nat.mul_div_cancel _ (natCard_eventuallyZeroSubmodule_pos T)]
  rfl

end RingCardinality

section Dimension

variable {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V] [Finite V]

/-- Over a division ring $F$ and finite $F$-vector space $V$,
$\dim_F W_0 + \dim_F W_1 = \dim_F V$. -/
theorem finrank_eventuallyZeroSubmodule_add_finrank_periodicSubmodule (T : Module.End F V) :
    Module.finrank F (eventuallyZeroSubmodule T) + Module.finrank F (periodicSubmodule T) =
      Module.finrank F V :=
  Submodule.finrank_add_eq_of_isCompl (isCompl_eventuallyZeroSubmodule_periodicSubmodule T)

end Dimension

section SpecialCases

variable {F V : Type*} [Semiring F] [AddCommMonoid V] [Module F V]

/-- For a nilpotent endomorphism $T$, `eventuallyZeroSubmodule T = ⊤`. -/
theorem eventuallyZeroSubmodule_eq_top_of_isNilpotent {T : Module.End F V}
    (hT : IsNilpotent T) : eventuallyZeroSubmodule T = ⊤ := by
  obtain ⟨k, hk⟩ := hT
  rw [eq_top_iff]
  intro v _
  exact ⟨k, by rw [hk, LinearMap.zero_apply]⟩

/-- For a nilpotent endomorphism $T$, `periodicSubmodule T = ⊥`. -/
theorem periodicSubmodule_eq_bot_of_isNilpotent {T : Module.End F V}
    (hT : IsNilpotent T) : periodicSubmodule T = ⊥ := by
  have h := disjoint_eventuallyZeroSubmodule_periodicSubmodule T
  rw [eventuallyZeroSubmodule_eq_top_of_isNilpotent hT, top_disjoint] at h
  exact h

/-- For a nilpotent endomorphism $T$, $0$ is the unique periodic point, so
`Nat.card (Function.periodicPts T) = 1`. -/
theorem natCard_periodicPts_eq_one_of_isNilpotent {T : Module.End F V}
    (hT : IsNilpotent T) : Nat.card (Function.periodicPts T) = 1 := by
  refine Nat.card_eq_one_iff_exists.mpr ⟨⟨0, (periodicSubmodule T).zero_mem⟩, fun x ↦ ?_⟩
  apply Subtype.ext
  have hx : x.1 ∈ (⊥ : Submodule F V) := by
    rw [← periodicSubmodule_eq_bot_of_isNilpotent hT]
    exact x.2
  exact (Submodule.mem_bot F).mp hx

/-- For an injective endomorphism $T$, `eventuallyZeroSubmodule T = ⊥`. -/
theorem eventuallyZeroSubmodule_eq_bot_of_injective {T : Module.End F V}
    (hT : Function.Injective T) : eventuallyZeroSubmodule T = ⊥ := by
  rw [eq_bot_iff]
  rintro v ⟨t, ht⟩
  rw [pow_apply_eq_iterate] at ht
  exact (Submodule.mem_bot F).mpr
    (hT.iterate t (ht.trans (Function.iterate_fixed (map_zero T) t).symm))

/-- On a finite module $V$, if $T$ is injective then `periodicSubmodule T = ⊤`. -/
theorem periodicSubmodule_eq_top_of_injective [Finite V] {T : Module.End F V}
    (hT : Function.Injective T) : periodicSubmodule T = ⊤ :=
  eq_top_iff.mpr fun v _ ↦ hT.mem_periodicPts v

/-- On a finite module $V$, if $T$ is injective then
`Nat.card (Function.periodicPts T) = Nat.card V`. -/
theorem natCard_periodicPts_eq_natCard_of_injective [Finite V] {T : Module.End F V}
    (hT : Function.Injective T) : Nat.card (Function.periodicPts T) = Nat.card V := by
  change Nat.card (periodicSubmodule T) = Nat.card V
  rw [periodicSubmodule_eq_top_of_injective hT]
  exact Nat.card_congr (Equiv.Set.univ V)

end SpecialCases

end Papers.arxiv_2502_19141
