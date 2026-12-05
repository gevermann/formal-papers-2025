module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John M. Campbell, "Semisimple algebras
   related to immaculate tableaux", arXiv:2507.02539, https://arxiv.org/abs/2507.02539v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.ContinuousMap.Ideals.Basic
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Papers.arxiv_2507_02539.Defs

/-!
# The Hewitt--Zuckerman Theorem and Semigroup Structure of $\mathbb{C}\mathcal{I}_n$

This module formalizes the Hewitt--Zuckerman criterion characterizing when a finite-dimensional
semisimple algebra over a field $F$ is isomorphic to a finite semigroup algebra $F[S]$, together
with its application to the immaculate algebra $\mathbb{C}\mathcal{I}_n$:

1. **Semigroup augmentation functional**: `semigroupAugmentation` constructs the augmentation
   non-unital $F$-algebra homomorphism $F[S] \to F$ sending $\sum_s c_s s \mapsto \sum_s c_s$ via
   `MonoidAlgebra.liftMagma`. Any non-unital $F$-algebra equivalence $A \simeq F[S]$ from a
   nontrivial unital $F$-algebra $A$ forces $S$ to be nonempty and yields a unital algebra character
   $A \to_F F$ (`augmentationAlgHom`).
2. **Forward Hewitt--Zuckerman theorem (`hewittZuckerman_forward`,
   `hewittZuckerman_forward_split`)**: if a nontrivial unital $F$-algebra $A$ admits a
   Wedderburn presentation and is isomorphic as a non-unital $F$-algebra to a semigroup algebra
   $F[S]$, then at least one Wedderburn simple block has degree $1$ and coefficient division algebra
   isomorphic to $F$.
3. **Explicit finite semigroup model and converse (`HZSemigroup`,
   `piMatrixEquivMonoidAlgebra_of_degree_one`, `hewittZuckerman_converse`,
   `hewittZuckerman_iff`): given a finite family of matrix blocks
   $\bigoplus_i \mathcal{M}_{d_i}(F)$ with a distinguished degree-$1$ block $i_0$, the explicit
   finite semigroup `HZSemigroup` yields a non-unital $F$-algebra isomorphism with
   $F[\mathrm{HZSemigroup}]$, completing the equivalence over algebraically closed fields.
4. **Immaculate algebra corollary (`immaculateAlgebra_is_semigroupAlgebra`)**: since the vertical
   composition $(1^n) \vDash n$ satisfies $g^{(1^n)} = 1$, $\mathbb{C}\mathcal{I}_n$ is isomorphic
   to a finite semigroup algebra over $\mathbb{C}$ for every $n \in \mathbb{N}$.

## Main declarations

- `Papers.arxiv_2507_02539.semigroupAugmentation`,
  `Papers.arxiv_2507_02539.semigroupAugmentation_single`,
  `Papers.arxiv_2507_02539.semigroupAugmentation_map_one`,
  `Papers.arxiv_2507_02539.augmentationAlgHom`.
- `Papers.arxiv_2507_02539.hewittZuckerman_forward`,
  `Papers.arxiv_2507_02539.hewittZuckerman_forward_split`,
  `Papers.arxiv_2507_02539.hewittZuckerman_forward_of_isSemisimpleRing`.
- `Papers.arxiv_2507_02539.HZSemigroup`,
  `Papers.arxiv_2507_02539.piMatrixEquivMonoidAlgebra`,
  `Papers.arxiv_2507_02539.piMatrixEquivMonoidAlgebra_of_degree_one`,
  `Papers.arxiv_2507_02539.hewittZuckerman_converse_split`,
  `Papers.arxiv_2507_02539.hewittZuckerman_converse`,
  `Papers.arxiv_2507_02539.hewittZuckerman_iff`.
- `Papers.arxiv_2507_02539.immaculateAlgebra_is_semigroupAlgebra`.

## Source correspondence

- Source file: `ImmaculateV617.tex` (Section 3.1, Hewitt--Zuckerman
  Theorem and the semigroup algebra corollary for $\mathbb{C}\mathcal{I}_n$).
- Forward direction: `hewittZuckerman_forward`, `hewittZuckerman_forward_split`,
  `hewittZuckerman_forward_of_isSemisimpleRing`.
- Converse direction and equivalence: `HZSemigroup`, `piMatrixEquivMonoidAlgebra`,
  `hewittZuckerman_converse_split`, `hewittZuckerman_converse`, `hewittZuckerman_iff`.
- Application to $\mathbb{C}\mathcal{I}_n$: `immaculateAlgebra_is_semigroupAlgebra`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped NonUnitalAlgEquiv

namespace Papers.arxiv_2507_02539

open Finset Module

/-! ### Semigroup augmentation functional and induced character -/

section Augmentation

/-- The augmentation functional $F[S] \to F$ on a magma or semigroup algebra, sending each
formal linear combination $\sum_{s \in S} c_s s$ to $\sum_{s \in S} c_s$. -/
noncomputable def semigroupAugmentation (F S : Type*) [CommSemiring F] [Mul S] :
    MonoidAlgebra F S →ₙₐ[F] F :=
  MonoidAlgebra.liftMagma (R := F) (M := S) (A := F)
    { toFun := fun _ ↦ 1
      map_mul' := fun _ _ ↦ (one_mul (1 : F)).symm }

/-- Definitional unfolding of `semigroupAugmentation`. -/
theorem semigroupAugmentation_def (F S : Type*) [CommSemiring F] [Mul S] :
    semigroupAugmentation F S =
      MonoidAlgebra.liftMagma (R := F) (M := S) (A := F)
        { toFun := fun _ ↦ 1
          map_mul' := fun _ _ ↦ (one_mul (1 : F)).symm } :=
  rfl

/-- Evaluating `semigroupAugmentation` on a monomial $c \cdot s$ returns $c$. -/
@[simp, grind =]
theorem semigroupAugmentation_single {F S : Type*} [CommSemiring F] [Mul S] (s : S) (c : F) :
    semigroupAugmentation F S (MonoidAlgebra.single s c) = c := by
  rw [semigroupAugmentation_def, MonoidAlgebra.liftMagma_apply_apply]
  simp

/-- If a nontrivial ring $A$ is non-unital $F$-algebra isomorphic to $F[S]$, then $S$ is
nonempty. -/
theorem nonempty_of_nonUnitalAlgEquiv_monoidAlgebra {F A S : Type*} [CommSemiring F] [Ring A]
    [Algebra F A] [Nontrivial A] [Mul S] (e : A ≃ₙₐ[F] MonoidAlgebra F S) :
    Nonempty S := by
  by_contra h
  rw [not_nonempty_iff] at h
  have hnt : Nontrivial (MonoidAlgebra F S) := e.toRingEquiv.injective.nontrivial
  have hsub : Subsingleton (MonoidAlgebra F S) :=
    (MonoidAlgebra.coeffEquiv (R := F) (M := S)).subsingleton
  exact @false_of_nontrivial_of_subsingleton (MonoidAlgebra F S) hnt hsub

/-- For any non-unital $F$-algebra equivalence $e$ from a nontrivial unital $F$-algebra $A$ to
$F[S]$, the augmentation functional evaluates to $1$ on $e(1_A)$. -/
theorem semigroupAugmentation_map_one {F A S : Type*} [CommSemiring F] [Ring A] [Algebra F A]
    [Nontrivial A] [Mul S] (e : A ≃ₙₐ[F] MonoidAlgebra F S) :
    semigroupAugmentation F S (e 1) = 1 := by
  obtain ⟨s₀⟩ := nonempty_of_nonUnitalAlgEquiv_monoidAlgebra e
  have hmul : e 1 * MonoidAlgebra.single s₀ (1 : F) = MonoidAlgebra.single s₀ 1 := by
    calc e 1 * MonoidAlgebra.single s₀ (1 : F)
        = e 1 * e (e.symm (MonoidAlgebra.single s₀ 1)) := by
          rw [NonUnitalAlgEquiv.apply_symm_apply]
      _ = e (1 * e.symm (MonoidAlgebra.single s₀ 1)) := (map_mul e _ _).symm
      _ = e (e.symm (MonoidAlgebra.single s₀ 1)) := by rw [one_mul]
      _ = MonoidAlgebra.single s₀ 1 := NonUnitalAlgEquiv.apply_symm_apply e _
  have haug := congrArg (semigroupAugmentation F S) hmul
  rw [map_mul, semigroupAugmentation_single, mul_one] at haug
  exact haug

/-- The unital $F$-algebra homomorphism $A \to_F F$ obtained by composing a non-unital equivalence
$A \simeq F[S]$ with `semigroupAugmentation`. -/
noncomputable def augmentationAlgHom {F A S : Type*} [CommSemiring F] [Ring A] [Algebra F A]
    [Nontrivial A] [Mul S] (e : A ≃ₙₐ[F] MonoidAlgebra F S) : A →ₐ[F] F where
  toFun a := semigroupAugmentation F S (e a)
  map_one' := semigroupAugmentation_map_one e
  map_mul' x y := by rw [map_mul, map_mul]
  map_zero' := by rw [map_zero, map_zero]
  map_add' x y := by rw [map_add, map_add]
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, semigroupAugmentation_map_one e,
      smul_eq_mul, mul_one]
    rfl

/-- Evaluating `augmentationAlgHom e` at `a` returns `semigroupAugmentation F S (e a)`. -/
@[simp, grind =]
theorem augmentationAlgHom_apply {F A S : Type*} [CommSemiring F] [Ring A] [Algebra F A]
    [Nontrivial A] [Mul S] (e : A ≃ₙₐ[F] MonoidAlgebra F S) (a : A) :
    augmentationAlgHom e a = semigroupAugmentation F S (e a) :=
  rfl

end Augmentation

/-! ### Forward direction of the Hewitt--Zuckerman theorem -/

section Forward

/-- **Hewitt--Zuckerman theorem (forward direction)**: if a nontrivial $F$-algebra $A$ with
Wedderburn presentation $P$ is isomorphic as a non-unital $F$-algebra to a semigroup algebra
$F[S]$, then some Wedderburn component has degree $1$ and division ring isomorphic to $F$. -/
theorem hewittZuckerman_forward {F A : Type*} [Field F] [Ring A] [Algebra F A] [Nontrivial A]
    (P : TauCeti.WedderburnAlgebraPresentation F A) {S : Type*} [Semigroup S]
    (hS : Nonempty (A ≃ₙₐ[F] MonoidAlgebra F S)) :
    ∃ i : Fin P.blockCount, P.degree i = 1 ∧ Nonempty (P.divisionRing i ≃ₐ[F] F) := by
  classical
  obtain ⟨e⟩ := hS
  let φ : A →ₐ[F] F := augmentationAlgHom e
  let ψ : (∀ i : Fin P.blockCount,
      Matrix (Fin (P.degree i)) (Fin (P.degree i)) (P.divisionRing i)) →ₐ[F] F :=
    φ.comp P.equiv.symm.toAlgHom
  have hsum1 : ∑ i : Fin P.blockCount,
      Pi.single i (1 : Matrix (Fin (P.degree i)) (Fin (P.degree i)) (P.divisionRing i)) = 1 := by
    ext j r c
    rw [Finset.sum_apply, Pi.one_apply, Finset.sum_eq_single j]
    · simp
    · intro k _ hkj
      simp [Pi.single_eq_of_ne hkj.symm]
    · simp
  have hsum_ψ : ∑ i : Fin P.blockCount,
      ψ (Pi.single i (1 : Matrix (Fin (P.degree i)) (Fin (P.degree i)) (P.divisionRing i))) =
        1 := by
    rw [← map_sum, hsum1, map_one]
  obtain ⟨i, _, hi0⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsum_ψ.trans_ne one_ne_zero)
  have hidemp : ψ (Pi.single i
      (1 : Matrix (Fin (P.degree i)) (Fin (P.degree i)) (P.divisionRing i))) = 1 := by
    have hsq : ψ (Pi.single i 1) * ψ (Pi.single i 1) = ψ (Pi.single i 1) := by
      rw [← map_mul, ← Pi.single_mul, mul_one]
    exact mul_left_cancel₀ hi0 (hsq.trans (mul_one _).symm)
  let χ : Matrix (Fin (P.degree i)) (Fin (P.degree i)) (P.divisionRing i) →ₐ[F] F :=
    { toFun M := ψ (Pi.single i M)
      map_one' := hidemp
      map_mul' M N := by rw [Pi.single_mul, map_mul]
      map_zero' := by rw [Pi.single_zero, map_zero]
      map_add' M N := by rw [Pi.single_add, map_add]
      commutes' r := by
        rw [Algebra.algebraMap_eq_smul_one, Pi.single_smul, map_smul, hidemp, smul_eq_mul, mul_one]
        rfl }
  have hdeg_pos : 0 < P.degree i := Nat.pos_of_ne_zero (NeZero.ne (P.degree i))
  have hdeg : P.degree i = 1 := by
    by_contra hne
    have htwo : 2 ≤ P.degree i := by omega
    have hdiag : ∀ a : Fin (P.degree i),
        χ (Matrix.single a a (1 : P.divisionRing i)) = 0 := by
      intro a
      have hnt : Nontrivial (Fin (P.degree i)) :=
        ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩⟩
      obtain ⟨b, hba⟩ := exists_ne a
      have hsq : χ (Matrix.single a b (1 : P.divisionRing i)) *
          χ (Matrix.single a b (1 : P.divisionRing i)) = 0 := by
        rw [← map_mul,
          Matrix.single_mul_single_of_ne (1 : P.divisionRing i) a b a hba 1, map_zero]
      have h0 : χ (Matrix.single a b (1 : P.divisionRing i)) = 0 := mul_self_eq_zero.mp hsq
      calc χ (Matrix.single a a (1 : P.divisionRing i))
          = χ (Matrix.single a b (1 : P.divisionRing i) *
              Matrix.single b a (1 : P.divisionRing i)) := by
            rw [Matrix.single_mul_single_same, mul_one]
        _ = χ (Matrix.single a b (1 : P.divisionRing i)) *
              χ (Matrix.single b a (1 : P.divisionRing i)) := map_mul χ _ _
        _ = 0 := by rw [h0, zero_mul]
    have h1 : (1 : F) = 0 := by
      calc (1 : F) = χ 1 := (map_one χ).symm
        _ = χ (∑ a : Fin (P.degree i), Matrix.single a a (1 : P.divisionRing i)) := by
            rw [Matrix.sum_single_one]
        _ = ∑ a : Fin (P.degree i), χ (Matrix.single a a (1 : P.divisionRing i)) := map_sum χ _ _
        _ = 0 := Finset.sum_eq_zero fun a _ ↦ hdiag a
    exact one_ne_zero h1
  let θ : P.divisionRing i →ₐ[F] F :=
    { toFun d := χ (Matrix.scalar (Fin (P.degree i)) d)
      map_one' := by rw [map_one, map_one]
      map_mul' x y := by rw [map_mul, map_mul]
      map_zero' := by rw [map_zero, map_zero]
      map_add' x y := by rw [map_add, map_add]
      commutes' r := by
        have hsm : Matrix.scalar (Fin (P.degree i)) (algebraMap F (P.divisionRing i) r) =
            algebraMap F (Matrix (Fin (P.degree i)) (Fin (P.degree i)) (P.divisionRing i))
              r := by
          rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
          ext a b
          by_cases hab : a = b <;> simp [Matrix.scalar, hab, Algebra.smul_def]
        rw [hsm, χ.commutes] }
  have hθ_inj : Function.Injective θ := θ.toRingHom.injective
  have hθ_surj : Function.Surjective θ :=
    fun c ↦ ⟨algebraMap F (P.divisionRing i) c, θ.commutes c⟩
  exact ⟨i, hdeg, ⟨AlgEquiv.ofBijective θ ⟨hθ_inj, hθ_surj⟩⟩⟩

/-- **Hewitt--Zuckerman theorem (split presentation form)**: if a nontrivial $F$-algebra $A$
with split Wedderburn presentation $P$ is non-unital $F$-algebra isomorphic to a semigroup algebra
$F[S]$, then some block of $P$ has degree $1$. -/
theorem hewittZuckerman_forward_split {F A : Type*} [Field F] [Ring A] [Algebra F A]
    [Nontrivial A] (P : TauCeti.SplitWedderburnAlgebraPresentation F A) {S : Type*} [Semigroup S]
    (hS : Nonempty (A ≃ₙₐ[F] MonoidAlgebra F S)) :
    ∃ i : Fin P.blockCount, P.degree i = 1 := by
  obtain ⟨i, hi, _⟩ := hewittZuckerman_forward P.toWedderburnAlgebraPresentation hS
  exact ⟨i, hi⟩

/-- **Hewitt--Zuckerman theorem (semisimple ring form)**: if a nontrivial semisimple $F$-algebra
$A$ is non-unital $F$-algebra isomorphic to a semigroup algebra $F[S]$, then some Wedderburn
component has degree $1$ and division ring isomorphic to $F$. -/
theorem hewittZuckerman_forward_of_isSemisimpleRing {F A : Type*} [Field F] [Ring A] [Algebra F A]
    [IsSemisimpleRing A] [Nontrivial A] {S : Type*} [Semigroup S]
    (hS : Nonempty (A ≃ₙₐ[F] MonoidAlgebra F S)) :
    let P := IsSemisimpleRing.wedderburnAlgebraPresentation F A
    ∃ i : Fin P.blockCount, P.degree i = 1 ∧ Nonempty (P.divisionRing i ≃ₐ[F] F) :=
  hewittZuckerman_forward (IsSemisimpleRing.wedderburnAlgebraPresentation F A) hS

end Forward

/-! ### Explicit finite semigroup model and converse direction -/

section Converse

/-- Index semigroup witnessing that any finite product of matrix algebras over $F$ containing a
degree-$1$ block $i_0$ is a finite semigroup algebra over $F$. Multiplication within a block
$i \ne i_0$ follows matrix unit composition and collapses all incompatible pairs and block-$i_0$
elements to the absorbing idempotent at block $i_0$. -/
@[ext]
structure HZSemigroup {m : ℕ} {d : Fin m → ℕ} (i₀ : Fin m) (hd₀ : d i₀ = 1) where
  /-- The Wedderburn matrix block index. -/
  block : Fin m
  /-- The row index inside the block. -/
  row : Fin (d block)
  /-- The column index inside the block. -/
  col : Fin (d block)

namespace HZSemigroup

/-- Equivalence between `HZSemigroup i₀ hd₀` and the dependent sigma type of matrix indices. -/
def sigmaEquiv {m : ℕ} {d : Fin m → ℕ} (i₀ : Fin m) (hd₀ : d i₀ = 1) :
    HZSemigroup i₀ hd₀ ≃ (i : Fin m) × Fin (d i) × Fin (d i) where
  toFun p := ⟨p.block, p.row, p.col⟩
  invFun x := ⟨x.1, x.2.1, x.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instDecidableEq {m : ℕ} {d : Fin m → ℕ} (i₀ : Fin m) (hd₀ : d i₀ = 1) :
    DecidableEq (HZSemigroup i₀ hd₀) :=
  (sigmaEquiv i₀ hd₀).decidableEq

instance instFintype {m : ℕ} {d : Fin m → ℕ} (i₀ : Fin m) (hd₀ : d i₀ = 1) :
    Fintype (HZSemigroup i₀ hd₀) :=
  Fintype.ofEquiv _ (sigmaEquiv i₀ hd₀).symm

/-- The distinguished absorbing idempotent element in the degree-$1$ block $i_0$. -/
def zeroElem {m : ℕ} {d : Fin m → ℕ} (i₀ : Fin m) (hd₀ : d i₀ = 1) :
    HZSemigroup i₀ hd₀ :=
  ⟨i₀, ⟨0, hd₀ ▸ Nat.one_pos⟩, ⟨0, hd₀ ▸ Nat.one_pos⟩⟩

/-- Definitional unfolding of `HZSemigroup.zeroElem`. -/
theorem zeroElem_def {m : ℕ} {d : Fin m → ℕ} (i₀ : Fin m) (hd₀ : d i₀ = 1) :
    zeroElem i₀ hd₀ = ⟨i₀, ⟨0, hd₀ ▸ Nat.one_pos⟩, ⟨0, hd₀ ▸ Nat.one_pos⟩⟩ :=
  rfl

/-- Any element of `HZSemigroup i₀ hd₀` lying in block $i_0$ equals `zeroElem i₀ hd₀`. -/
theorem eq_zeroElem_of_block_eq {m : ℕ} {d : Fin m → ℕ} {i₀ : Fin m} {hd₀ : d i₀ = 1}
    {p : HZSemigroup i₀ hd₀} (hp : p.block = i₀) : p = zeroElem i₀ hd₀ := by
  rcases p with ⟨b, r, c⟩
  dsimp only at hp
  subst hp
  simp only [zeroElem]
  congr 1 <;> exact Fin.ext (by omega)

/-- Explicit semigroup multiplication on `HZSemigroup i₀ hd₀`. -/
def mul {m : ℕ} {d : Fin m → ℕ} {i₀ : Fin m} {hd₀ : d i₀ = 1}
    (p q : HZSemigroup i₀ hd₀) : HZSemigroup i₀ hd₀ :=
  if h : p.block ≠ i₀ ∧ p.block = q.block ∧ (p.col : ℕ) = (q.row : ℕ) then
    ⟨p.block, p.row, h.2.1 ▸ q.col⟩
  else
    zeroElem i₀ hd₀

private theorem mul_eq_of_eq_aux {m : ℕ} {d : Fin m → ℕ} {i₀ : Fin m} {hd₀ : d i₀ = 1}
    (p q : HZSemigroup i₀ hd₀) (hb : p.block ≠ i₀) (hbk : p.block = q.block)
    (hc : (p.col : ℕ) = (q.row : ℕ)) :
    mul p q = ⟨p.block, p.row, hbk ▸ q.col⟩ := by
  dsimp only [mul]
  split_ifs with h
  · rfl
  · exact False.elim (h ⟨hb, hbk, hc⟩)

private theorem mul_eq_zeroElem_aux {m : ℕ} {d : Fin m → ℕ} {i₀ : Fin m} {hd₀ : d i₀ = 1}
    (p q : HZSemigroup i₀ hd₀)
    (h : ¬(p.block ≠ i₀ ∧ p.block = q.block ∧ (p.col : ℕ) = (q.row : ℕ))) :
    mul p q = zeroElem i₀ hd₀ := by
  dsimp only [mul]
  split_ifs
  rfl

/-- Associativity of semigroup multiplication on `HZSemigroup i₀ hd₀`. -/
theorem mul_assoc {m : ℕ} {d : Fin m → ℕ} {i₀ : Fin m} {hd₀ : d i₀ = 1}
    (p q r : HZSemigroup i₀ hd₀) : mul (mul p q) r = mul p (mul q r) := by
  rcases p with ⟨bp, rp, cp⟩
  rcases q with ⟨bq, rq, cq⟩
  rcases r with ⟨br, rr, cr⟩
  by_cases hp : bp ≠ i₀ ∧ bp = bq ∧ (cp : ℕ) = (rq : ℕ)
  · rcases hp with ⟨hpi, rfl, hcr⟩
    obtain rfl := Fin.ext hcr
    have hpq : mul (⟨bp, rp, cp⟩ : HZSemigroup i₀ hd₀) ⟨bp, cp, cq⟩ = ⟨bp, rp, cq⟩ :=
      mul_eq_of_eq_aux ⟨bp, rp, cp⟩ ⟨bp, cp, cq⟩ hpi rfl rfl
    rw [hpq]
    by_cases hq : bp ≠ i₀ ∧ bp = br ∧ (cq : ℕ) = (rr : ℕ)
    · rcases hq with ⟨_, rfl, hcr'⟩
      obtain rfl := Fin.ext hcr'
      have h1 : mul (⟨bp, rp, cq⟩ : HZSemigroup i₀ hd₀) ⟨bp, cq, cr⟩ = ⟨bp, rp, cr⟩ :=
        mul_eq_of_eq_aux ⟨bp, rp, cq⟩ ⟨bp, cq, cr⟩ hpi rfl rfl
      have h2 : mul (⟨bp, cp, cq⟩ : HZSemigroup i₀ hd₀) ⟨bp, cq, cr⟩ = ⟨bp, cp, cr⟩ :=
        mul_eq_of_eq_aux ⟨bp, cp, cq⟩ ⟨bp, cq, cr⟩ hpi rfl rfl
      have h3 : mul (⟨bp, rp, cp⟩ : HZSemigroup i₀ hd₀) ⟨bp, cp, cr⟩ = ⟨bp, rp, cr⟩ :=
        mul_eq_of_eq_aux ⟨bp, rp, cp⟩ ⟨bp, cp, cr⟩ hpi rfl rfl
      rw [h1, h2, h3]
    · have h1 : mul (⟨bp, rp, cq⟩ : HZSemigroup i₀ hd₀) ⟨br, rr, cr⟩ = zeroElem i₀ hd₀ :=
        mul_eq_zeroElem_aux _ _ hq
      have h2 : mul (⟨bp, cp, cq⟩ : HZSemigroup i₀ hd₀) ⟨br, rr, cr⟩ = zeroElem i₀ hd₀ :=
        mul_eq_zeroElem_aux _ _ hq
      have h3 : mul (⟨bp, rp, cp⟩ : HZSemigroup i₀ hd₀) (zeroElem i₀ hd₀) =
          zeroElem i₀ hd₀ :=
        mul_eq_zeroElem_aux _ _ (fun h ↦ hpi h.2.1)
      rw [h1, h2, h3]
  · have h1 : mul (⟨bp, rp, cp⟩ : HZSemigroup i₀ hd₀) ⟨bq, rq, cq⟩ = zeroElem i₀ hd₀ :=
      mul_eq_zeroElem_aux _ _ hp
    have h2 : mul (zeroElem i₀ hd₀) (⟨br, rr, cr⟩ : HZSemigroup i₀ hd₀) = zeroElem i₀ hd₀ :=
      mul_eq_zeroElem_aux _ _ (fun h ↦ h.1 rfl)
    rw [h1, h2]
    by_cases hq : bq ≠ i₀ ∧ bq = br ∧ (cq : ℕ) = (rr : ℕ)
    · rcases hq with ⟨hqi, rfl, hcr'⟩
      obtain rfl := Fin.ext hcr'
      have h3 : mul (⟨bq, rq, cq⟩ : HZSemigroup i₀ hd₀) ⟨bq, cq, cr⟩ = ⟨bq, rq, cr⟩ :=
        mul_eq_of_eq_aux ⟨bq, rq, cq⟩ ⟨bq, cq, cr⟩ hqi rfl rfl
      have h4 : mul (⟨bp, rp, cp⟩ : HZSemigroup i₀ hd₀) ⟨bq, rq, cr⟩ = zeroElem i₀ hd₀ :=
        mul_eq_zeroElem_aux _ _ hp
      rw [h3, h4]
    · have h3 : mul (⟨bq, rq, cq⟩ : HZSemigroup i₀ hd₀) ⟨br, rr, cr⟩ = zeroElem i₀ hd₀ :=
        mul_eq_zeroElem_aux _ _ hq
      have h4 : mul (⟨bp, rp, cp⟩ : HZSemigroup i₀ hd₀) (zeroElem i₀ hd₀) =
          zeroElem i₀ hd₀ :=
        mul_eq_zeroElem_aux _ _ (fun h ↦ h.1 h.2.1)
      rw [h3, h4]

instance instSemigroup {m : ℕ} {d : Fin m → ℕ} (i₀ : Fin m) (hd₀ : d i₀ = 1) :
    Semigroup (HZSemigroup i₀ hd₀) where
  mul := mul
  mul_assoc := mul_assoc

/-- Definitional unfolding of multiplication on `HZSemigroup i₀ hd₀`. -/
theorem mul_def {m : ℕ} {d : Fin m → ℕ} {i₀ : Fin m} {hd₀ : d i₀ = 1}
    (p q : HZSemigroup i₀ hd₀) :
    p * q =
      if h : p.block ≠ i₀ ∧ p.block = q.block ∧ (p.col : ℕ) = (q.row : ℕ) then
        ⟨p.block, p.row, h.2.1 ▸ q.col⟩
      else
        zeroElem i₀ hd₀ :=
  rfl

/-- Multiplication of two matching off-$i_0$ matrix-unit indices. -/
theorem mul_eq_of_eq {m : ℕ} {d : Fin m → ℕ} {i₀ : Fin m} {hd₀ : d i₀ = 1}
    {p q : HZSemigroup i₀ hd₀} (hb : p.block ≠ i₀) (hbk : p.block = q.block)
    (hc : (p.col : ℕ) = (q.row : ℕ)) :
    p * q = ⟨p.block, p.row, hbk ▸ q.col⟩ :=
  mul_eq_of_eq_aux p q hb hbk hc

/-- Multiplication of incompatible or block-$i_0$ indices yields `zeroElem i₀ hd₀`. -/
theorem mul_eq_zeroElem {m : ℕ} {d : Fin m → ℕ} {i₀ : Fin m} {hd₀ : d i₀ = 1}
    {p q : HZSemigroup i₀ hd₀}
    (h : ¬(p.block ≠ i₀ ∧ p.block = q.block ∧ (p.col : ℕ) = (q.row : ℕ))) :
    p * q = zeroElem i₀ hd₀ :=
  mul_eq_zeroElem_aux p q h

/-- Left multiplication by `zeroElem i₀ hd₀` yields `zeroElem i₀ hd₀`. -/
@[simp, grind =]
theorem zeroElem_mul {m : ℕ} {d : Fin m → ℕ} (i₀ : Fin m) (hd₀ : d i₀ = 1)
    (q : HZSemigroup i₀ hd₀) :
    zeroElem i₀ hd₀ * q = zeroElem i₀ hd₀ :=
  mul_eq_zeroElem fun h ↦ h.1 rfl

/-- Right multiplication by `zeroElem i₀ hd₀` yields `zeroElem i₀ hd₀`. -/
@[simp, grind =]
theorem mul_zeroElem {m : ℕ} {d : Fin m → ℕ} (i₀ : Fin m) (hd₀ : d i₀ = 1)
    (p : HZSemigroup i₀ hd₀) :
    p * zeroElem i₀ hd₀ = zeroElem i₀ hd₀ :=
  mul_eq_zeroElem fun h ↦ h.1 h.2.1

end HZSemigroup

/-- The shifted matrix-unit basis element $h_p$ inside $\bigoplus_i \mathcal{M}_{d_i}(F)$:
$e_0$ for $p$ in the degree-$1$ block $i_0$, and $e_0 + e_{p}$ for $p$ in any block $i \ne i_0$. -/
noncomputable def hzBasisElem (F : Type*) [CommSemiring F] {m : ℕ} {d : Fin m → ℕ}
    (i₀ : Fin m) (hd₀ : d i₀ = 1) (p : HZSemigroup i₀ hd₀) :
    ∀ i : Fin m, Matrix (Fin (d i)) (Fin (d i)) F :=
  if p.block = i₀ then
    Pi.single i₀ (Matrix.single ⟨0, hd₀ ▸ Nat.one_pos⟩ ⟨0, hd₀ ▸ Nat.one_pos⟩ (1 : F))
  else
    Pi.single i₀ (Matrix.single ⟨0, hd₀ ▸ Nat.one_pos⟩ ⟨0, hd₀ ▸ Nat.one_pos⟩ (1 : F)) +
      Pi.single p.block (Matrix.single p.row p.col (1 : F))

/-- Definitional unfolding of `hzBasisElem`. -/
theorem hzBasisElem_def (F : Type*) [CommSemiring F] {m : ℕ} {d : Fin m → ℕ}
    (i₀ : Fin m) (hd₀ : d i₀ = 1) (p : HZSemigroup i₀ hd₀) :
    hzBasisElem F i₀ hd₀ p =
      if p.block = i₀ then
        Pi.single i₀ (Matrix.single ⟨0, hd₀ ▸ Nat.one_pos⟩ ⟨0, hd₀ ▸ Nat.one_pos⟩ (1 : F))
      else
        Pi.single i₀ (Matrix.single ⟨0, hd₀ ▸ Nat.one_pos⟩ ⟨0, hd₀ ▸ Nat.one_pos⟩ (1 : F)) +
          Pi.single p.block (Matrix.single p.row p.col (1 : F)) :=
  rfl

/-- Evaluating `hzBasisElem` at `HZSemigroup.zeroElem i₀ hd₀` returns the block-$i_0$ unit. -/
theorem hzBasisElem_zeroElem (F : Type*) [CommSemiring F] {m : ℕ} {d : Fin m → ℕ}
    (i₀ : Fin m) (hd₀ : d i₀ = 1) :
    hzBasisElem F i₀ hd₀ (HZSemigroup.zeroElem i₀ hd₀) =
      Pi.single i₀ (Matrix.single ⟨0, hd₀ ▸ Nat.one_pos⟩ ⟨0, hd₀ ▸ Nat.one_pos⟩ (1 : F)) := by
  rw [hzBasisElem_def]
  simp [HZSemigroup.zeroElem]

/-- Evaluating `hzBasisElem` at an off-$i_0$ index $p$ returns $e_0 + e_p$. -/
theorem hzBasisElem_of_block_ne (F : Type*) [CommSemiring F] {m : ℕ} {d : Fin m → ℕ}
    {i₀ : Fin m} {hd₀ : d i₀ = 1} {p : HZSemigroup i₀ hd₀} (hp : p.block ≠ i₀) :
    hzBasisElem F i₀ hd₀ p =
      Pi.single i₀ (Matrix.single ⟨0, hd₀ ▸ Nat.one_pos⟩ ⟨0, hd₀ ▸ Nat.one_pos⟩ (1 : F)) +
        Pi.single p.block (Matrix.single p.row p.col (1 : F)) := by
  rw [hzBasisElem_def]
  simp [hp]

/-- The shifted basis `hzBasisElem` is multiplicative for `HZSemigroup` multiplication. -/
theorem hzBasisElem_mul (F : Type*) [CommSemiring F] {m : ℕ} {d : Fin m → ℕ}
    (i₀ : Fin m) (hd₀ : d i₀ = 1) (p q : HZSemigroup i₀ hd₀) :
    hzBasisElem F i₀ hd₀ (p * q) = hzBasisElem F i₀ hd₀ p * hzBasisElem F i₀ hd₀ q := by
  let e₀ : ∀ i : Fin m, Matrix (Fin (d i)) (Fin (d i)) F :=
    Pi.single i₀ (Matrix.single ⟨0, hd₀ ▸ Nat.one_pos⟩ ⟨0, hd₀ ▸ Nat.one_pos⟩ (1 : F))
  have he₀_sq : e₀ * e₀ = e₀ := by
    simp only [e₀, ← Pi.single_mul, Matrix.single_mul_single_same, mul_one]
  have he₀_mul_ne : ∀ (j : Fin m) (M : Matrix (Fin (d j)) (Fin (d j)) F),
      j ≠ i₀ → e₀ * Pi.single j M = 0 := by
    intro j M hj
    rw [← Pi.single_mul_left, Pi.single_eq_of_ne hj.symm, mul_zero, Pi.single_zero]
  have hmul_e₀_ne : ∀ (j : Fin m) (M : Matrix (Fin (d j)) (Fin (d j)) F),
      j ≠ i₀ → Pi.single j M * e₀ = 0 := by
    intro j M hj
    rw [← Pi.single_mul_right, Pi.single_eq_of_ne hj.symm, zero_mul, Pi.single_zero]
  rcases p with ⟨bp, rp, cp⟩
  rcases q with ⟨bq, rq, cq⟩
  by_cases hpi : bp = i₀
  · have hp0 : (⟨bp, rp, cp⟩ : HZSemigroup i₀ hd₀) = HZSemigroup.zeroElem i₀ hd₀ :=
      HZSemigroup.eq_zeroElem_of_block_eq hpi
    rw [hp0, HZSemigroup.zeroElem_mul, hzBasisElem_zeroElem]
    by_cases hqi : bq = i₀
    · have hq0 : (⟨bq, rq, cq⟩ : HZSemigroup i₀ hd₀) = HZSemigroup.zeroElem i₀ hd₀ :=
        HZSemigroup.eq_zeroElem_of_block_eq hqi
      rw [hq0, hzBasisElem_zeroElem]
      exact he₀_sq.symm
    · rw [hzBasisElem_of_block_ne F hqi, mul_add]
      change e₀ = e₀ * e₀ + e₀ * Pi.single bq (Matrix.single rq cq 1)
      rw [he₀_sq, he₀_mul_ne bq _ hqi, add_zero]
  · by_cases hqi : bq = i₀
    · have hq0 : (⟨bq, rq, cq⟩ : HZSemigroup i₀ hd₀) = HZSemigroup.zeroElem i₀ hd₀ :=
        HZSemigroup.eq_zeroElem_of_block_eq hqi
      rw [hq0, HZSemigroup.mul_zeroElem, hzBasisElem_zeroElem, hzBasisElem_of_block_ne F hpi,
        add_mul]
      change e₀ = e₀ * e₀ + Pi.single bp (Matrix.single rp cp 1) * e₀
      rw [he₀_sq, hmul_e₀_ne bp _ hpi, add_zero]
    · conv_rhs =>
        rw [hzBasisElem_of_block_ne F hpi, hzBasisElem_of_block_ne F hqi]
      have hexp :
          (e₀ + Pi.single bp (Matrix.single rp cp (1 : F))) *
            (e₀ + Pi.single bq (Matrix.single rq cq (1 : F))) =
            e₀ + Pi.single bp (Matrix.single rp cp (1 : F)) *
              Pi.single bq (Matrix.single rq cq (1 : F)) := by
        rw [add_mul, mul_add, mul_add, he₀_sq, he₀_mul_ne bq _ hqi, hmul_e₀_ne bp _ hpi,
          add_zero, zero_add]
      change _ = (e₀ + Pi.single bp (Matrix.single rp cp (1 : F))) *
        (e₀ + Pi.single bq (Matrix.single rq cq (1 : F)))
      rw [hexp]
      by_cases hbk : bp = bq
      · subst hbk
        by_cases hcr : cp = rq
        · subst hcr
          have hmul :
              (⟨bp, rp, cp⟩ : HZSemigroup i₀ hd₀) * ⟨bp, cp, cq⟩ = ⟨bp, rp, cq⟩ :=
            HZSemigroup.mul_eq_of_eq (p := ⟨bp, rp, cp⟩) (q := ⟨bp, cp, cq⟩) hpi rfl rfl
          rw [hmul, hzBasisElem_of_block_ne F hpi, ← Pi.single_mul,
            Matrix.single_mul_single_same, mul_one]
        · have hcr_val : (cp : ℕ) ≠ (rq : ℕ) := fun h ↦ hcr (Fin.ext h)
          rw [HZSemigroup.mul_eq_zeroElem (fun h ↦ hcr_val h.2.2), hzBasisElem_zeroElem,
            ← Pi.single_mul, Matrix.single_mul_single_of_ne _ _ _ _ hcr, Pi.single_zero, add_zero]
      · rw [HZSemigroup.mul_eq_zeroElem (fun h ↦ hbk h.2.1), hzBasisElem_zeroElem,
          ← Pi.single_mul_left, Pi.single_eq_of_ne hbk, mul_zero, Pi.single_zero, add_zero]

/-- Multiplicative homomorphism embedding `HZSemigroup i₀ hd₀` into the product of matrix
algebras. -/
noncomputable def hzMulHom (F : Type*) [CommSemiring F] {m : ℕ} {d : Fin m → ℕ}
    (i₀ : Fin m) (hd₀ : d i₀ = 1) :
    HZSemigroup i₀ hd₀ →ₙ* (∀ i : Fin m, Matrix (Fin (d i)) (Fin (d i)) F) where
  toFun := hzBasisElem F i₀ hd₀
  map_mul' := hzBasisElem_mul F i₀ hd₀

/-- Non-unital $F$-algebra homomorphism from $F[\mathrm{HZSemigroup}\, i_0]$ onto
$\bigoplus_i \mathcal{M}_{d_i}(F)$. -/
noncomputable def monoidAlgebraToPiMatrix (F : Type*) [CommSemiring F] {m : ℕ} {d : Fin m → ℕ}
    (i₀ : Fin m) (hd₀ : d i₀ = 1) :
    MonoidAlgebra F (HZSemigroup i₀ hd₀) →ₙₐ[F]
      (∀ i : Fin m, Matrix (Fin (d i)) (Fin (d i)) F) :=
  MonoidAlgebra.liftMagma F (hzMulHom F i₀ hd₀)

/-- Evaluating `monoidAlgebraToPiMatrix` on a single basis monomial. -/
@[simp, grind =]
theorem monoidAlgebraToPiMatrix_single (F : Type*) [CommSemiring F] {m : ℕ} {d : Fin m → ℕ}
    (i₀ : Fin m) (hd₀ : d i₀ = 1) (p : HZSemigroup i₀ hd₀) (c : F) :
    monoidAlgebraToPiMatrix F i₀ hd₀ (MonoidAlgebra.single p c) =
      c • hzBasisElem F i₀ hd₀ p := by
  have h1 : MonoidAlgebra.single p c = c • MonoidAlgebra.single p (1 : F) := by simp
  rw [h1, map_smul, monoidAlgebraToPiMatrix, ← MonoidAlgebra.ofMagma_apply,
    MonoidAlgebra.liftMagma_apply_apply]
  simp
  rfl

/-- Inverse $F$-linear map from $\bigoplus_i \mathcal{M}_{d_i}(F)$ to
$F[\mathrm{HZSemigroup}\, i_0]$. -/
noncomputable def piMatrixToMonoidAlgebra (F : Type*) [CommRing F] {m : ℕ} {d : Fin m → ℕ}
    (i₀ : Fin m) (hd₀ : d i₀ = 1) :
    (∀ i : Fin m, Matrix (Fin (d i)) (Fin (d i)) F) →ₗ[F]
      MonoidAlgebra F (HZSemigroup i₀ hd₀) :=
  (piMatrixBasis (k := F) (fun i : Fin m ↦ Fin (d i))).constr F fun x ↦
    if x.1 = i₀ then
      MonoidAlgebra.single (HZSemigroup.zeroElem i₀ hd₀) 1
    else
      MonoidAlgebra.single ⟨x.1, x.2.1, x.2.2⟩ 1 -
        MonoidAlgebra.single (HZSemigroup.zeroElem i₀ hd₀) 1

/-- Right-inverse identity `monoidAlgebraToPiMatrix ∘ piMatrixToMonoidAlgebra = id`. -/
theorem monoidAlgebraToPiMatrix_comp_piMatrixToMonoidAlgebra (F : Type*) [CommRing F]
    {m : ℕ} {d : Fin m → ℕ} (i₀ : Fin m) (hd₀ : d i₀ = 1)
    (x : ∀ i : Fin m, Matrix (Fin (d i)) (Fin (d i)) F) :
    monoidAlgebraToPiMatrix F i₀ hd₀ (piMatrixToMonoidAlgebra F i₀ hd₀ x) = x := by
  let φLin : MonoidAlgebra F (HZSemigroup i₀ hd₀) →ₗ[F]
      (∀ i : Fin m, Matrix (Fin (d i)) (Fin (d i)) F) :=
    { toFun := monoidAlgebraToPiMatrix F i₀ hd₀
      map_add' := map_add _
      map_smul' := map_smul _ }
  have hid : φLin.comp (piMatrixToMonoidAlgebra F i₀ hd₀) = LinearMap.id := by
    apply (piMatrixBasis (k := F) (fun i : Fin m ↦ Fin (d i))).ext
    rintro ⟨i, r, c⟩
    change monoidAlgebraToPiMatrix F i₀ hd₀
        (piMatrixToMonoidAlgebra F i₀ hd₀
          (piMatrixBasis (k := F) (fun i : Fin m ↦ Fin (d i)) ⟨i, r, c⟩)) =
      piMatrixBasis (k := F) (fun i : Fin m ↦ Fin (d i)) ⟨i, r, c⟩
    rw [piMatrixToMonoidAlgebra, Module.Basis.constr_basis]
    dsimp only
    by_cases hi : i = i₀
    · subst hi
      simp only [↓reduceIte, monoidAlgebraToPiMatrix_single, one_smul, hzBasisElem_zeroElem,
        piMatrixBasis_apply]
      congr 2 <;> exact Fin.ext (by omega)
    · simp only [hi, ↓reduceIte, map_sub, monoidAlgebraToPiMatrix_single, one_smul,
        hzBasisElem_zeroElem, hzBasisElem_of_block_ne F (p := ⟨i, r, c⟩) hi, add_sub_cancel_left,
        piMatrixBasis_apply]
  exact congrArg (fun f ↦ f x) hid

/-- Left-inverse identity `piMatrixToMonoidAlgebra ∘ monoidAlgebraToPiMatrix = id`. -/
theorem piMatrixToMonoidAlgebra_comp_monoidAlgebraToPiMatrix (F : Type*) [CommRing F]
    {m : ℕ} {d : Fin m → ℕ} (i₀ : Fin m) (hd₀ : d i₀ = 1)
    (y : MonoidAlgebra F (HZSemigroup i₀ hd₀)) :
    piMatrixToMonoidAlgebra F i₀ hd₀ (monoidAlgebraToPiMatrix F i₀ hd₀ y) = y := by
  induction y using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x z hx hz => rw [map_add, map_add, hx, hz]
  | single p c =>
    have h1 : MonoidAlgebra.single p c = c • MonoidAlgebra.single p (1 : F) := by simp
    conv_lhs => rw [h1, map_smul, map_smul]
    conv_rhs => rw [h1]
    congr 1
    rw [monoidAlgebraToPiMatrix_single, one_smul]
    rcases p with ⟨i, r, c'⟩
    by_cases hi : i = i₀
    · have hp0 : (⟨i, r, c'⟩ : HZSemigroup i₀ hd₀) = HZSemigroup.zeroElem i₀ hd₀ :=
        HZSemigroup.eq_zeroElem_of_block_eq hi
      rw [hp0, hzBasisElem_zeroElem]
      have hbasis :
          Pi.single i₀
              (Matrix.single ⟨0, hd₀ ▸ Nat.one_pos⟩ ⟨0, hd₀ ▸ Nat.one_pos⟩ (1 : F)) =
            piMatrixBasis (k := F) (fun i : Fin m ↦ Fin (d i))
              ⟨i₀, ⟨0, hd₀ ▸ Nat.one_pos⟩, ⟨0, hd₀ ▸ Nat.one_pos⟩⟩ :=
        (piMatrixBasis_apply (k := F) (fun i : Fin m ↦ Fin (d i))
          ⟨i₀, ⟨0, hd₀ ▸ Nat.one_pos⟩, ⟨0, hd₀ ▸ Nat.one_pos⟩⟩).symm
      rw [hbasis, piMatrixToMonoidAlgebra, Module.Basis.constr_basis]
      simp
    · rw [hzBasisElem_of_block_ne F hi]
      have hb0 :
          Pi.single i₀
              (Matrix.single ⟨0, hd₀ ▸ Nat.one_pos⟩ ⟨0, hd₀ ▸ Nat.one_pos⟩ (1 : F)) =
            piMatrixBasis (k := F) (fun i : Fin m ↦ Fin (d i))
              ⟨i₀, ⟨0, hd₀ ▸ Nat.one_pos⟩, ⟨0, hd₀ ▸ Nat.one_pos⟩⟩ :=
        (piMatrixBasis_apply (k := F) (fun i : Fin m ↦ Fin (d i))
          ⟨i₀, ⟨0, hd₀ ▸ Nat.one_pos⟩, ⟨0, hd₀ ▸ Nat.one_pos⟩⟩).symm
      have hbp :
          Pi.single i (Matrix.single r c' (1 : F)) =
            piMatrixBasis (k := F) (fun i : Fin m ↦ Fin (d i)) ⟨i, r, c'⟩ :=
        (piMatrixBasis_apply (k := F) (fun i : Fin m ↦ Fin (d i)) ⟨i, r, c'⟩).symm
      rw [hb0, hbp, map_add, piMatrixToMonoidAlgebra, Module.Basis.constr_basis,
        Module.Basis.constr_basis]
      simp [hi]

/-- Explicit non-unital $F$-algebra equivalence between $\bigoplus_i \mathcal{M}_{d_i}(F)$ and
the finite semigroup algebra $F[\mathrm{HZSemigroup}\, i_0]$ when $d_{i_0} = 1$. -/
noncomputable def piMatrixEquivMonoidAlgebra (F : Type*) [Field F] {m : ℕ} {d : Fin m → ℕ}
    (i₀ : Fin m) (hd₀ : d i₀ = 1) :
    (∀ i : Fin m, Matrix (Fin (d i)) (Fin (d i)) F) ≃ₙₐ[F]
      MonoidAlgebra F (HZSemigroup i₀ hd₀) :=
  let φ := monoidAlgebraToPiMatrix F i₀ hd₀
  let ψ := piMatrixToMonoidAlgebra F i₀ hd₀
  let e : MonoidAlgebra F (HZSemigroup i₀ hd₀) ≃ₙₐ[F]
      (∀ i : Fin m, Matrix (Fin (d i)) (Fin (d i)) F) :=
    { toFun := φ
      invFun := ψ
      left_inv := piMatrixToMonoidAlgebra_comp_monoidAlgebraToPiMatrix F i₀ hd₀
      right_inv := monoidAlgebraToPiMatrix_comp_piMatrixToMonoidAlgebra F i₀ hd₀
      map_mul' := map_mul φ
      map_add' := map_add φ
      map_smul' := map_smul φ }
  e.symm

/-- Evaluating `(piMatrixEquivMonoidAlgebra F i₀ hd₀).symm` at `MonoidAlgebra.single p c` gives
`c • hzBasisElem F i₀ hd₀ p`. -/
@[simp, grind =]
theorem piMatrixEquivMonoidAlgebra_symm_single (F : Type*) [Field F] {m : ℕ} {d : Fin m → ℕ}
    (i₀ : Fin m) (hd₀ : d i₀ = 1) (p : HZSemigroup i₀ hd₀) (c : F) :
    (piMatrixEquivMonoidAlgebra F i₀ hd₀).symm (MonoidAlgebra.single p c) =
      c • hzBasisElem F i₀ hd₀ p :=
  monoidAlgebraToPiMatrix_single F i₀ hd₀ p c

/-- Any finite product of matrix algebras over a field $F$ having at least one block of degree
$1$ is non-unital $F$-algebra isomorphic to the finite semigroup algebra
$F[\mathrm{HZSemigroup}\, i_0]$. -/
theorem piMatrixEquivMonoidAlgebra_of_degree_one {F : Type*} [Field F] {m : ℕ} {d : Fin m → ℕ}
    (i₀ : Fin m) (hd₀ : d i₀ = 1) :
    Nonempty ((∀ i : Fin m, Matrix (Fin (d i)) (Fin (d i)) F) ≃ₙₐ[F]
      MonoidAlgebra F (HZSemigroup i₀ hd₀)) :=
  ⟨piMatrixEquivMonoidAlgebra F i₀ hd₀⟩

private def algEquivToNonUnitalAlgEquiv {R A B : Type*} [Semiring A] [Semiring B]
    [CommSemiring R] [Algebra R A] [Algebra R B] (e : A ≃ₐ[R] B) : A ≃ₙₐ[R] B where
  toRingEquiv := e.toRingEquiv
  map_smul' := map_smul e

/-- **Hewitt--Zuckerman theorem (split converse)**: any $F$-algebra admitting a split Wedderburn
presentation with at least one block of degree $1$ is isomorphic as a non-unital $F$-algebra to
a finite semigroup algebra $F[S]$. -/
theorem hewittZuckerman_converse_split {F A : Type*} [Field F] [Ring A] [Algebra F A]
    (P : TauCeti.SplitWedderburnAlgebraPresentation F A)
    (h : ∃ i₀ : Fin P.blockCount, P.degree i₀ = 1) :
    ∃ (S : Type) (_ : Fintype S) (_ : Semigroup S),
      Nonempty (A ≃ₙₐ[F] MonoidAlgebra F S) := by
  obtain ⟨i₀, hd₀⟩ := h
  exact ⟨HZSemigroup i₀ hd₀, inferInstance, inferInstance,
    ⟨(algEquivToNonUnitalAlgEquiv P.equiv).trans (piMatrixEquivMonoidAlgebra F i₀ hd₀)⟩⟩

/-- **Hewitt--Zuckerman theorem (converse direction)**: a finite-dimensional semisimple algebra
over an algebraically closed field $F$ having a simple component of order $1$ is non-unital
$F$-algebra isomorphic to a finite semigroup algebra $F[S]$. -/
theorem hewittZuckerman_converse {F A : Type*} [Field F] [IsAlgClosed F] [Ring A] [Algebra F A]
    [IsSemisimpleRing A] [FiniteDimensional F A]
    (h : ∃ i₀ : Fin (IsSemisimpleRing.splitWedderburnAlgebraPresentation F A).blockCount,
      (IsSemisimpleRing.splitWedderburnAlgebraPresentation F A).degree i₀ = 1) :
    ∃ (S : Type) (_ : Fintype S) (_ : Semigroup S),
      Nonempty (A ≃ₙₐ[F] MonoidAlgebra F S) :=
  hewittZuckerman_converse_split (IsSemisimpleRing.splitWedderburnAlgebraPresentation F A) h

/-- **Hewitt--Zuckerman theorem**: a nontrivial finite-dimensional semisimple algebra $A$ over an
algebraically closed field $F$ is isomorphic as a non-unital $F$-algebra to a finite semigroup
algebra $F[S]$ if and only if at least one of its Wedderburn components has degree $1$. -/
theorem hewittZuckerman_iff {F A : Type*} [Field F] [IsAlgClosed F] [Ring A] [Algebra F A]
    [IsSemisimpleRing A] [FiniteDimensional F A] [Nontrivial A] :
    (∃ (S : Type) (_ : Fintype S) (_ : Semigroup S),
      Nonempty (A ≃ₙₐ[F] MonoidAlgebra F S)) ↔
      ∃ i, (IsSemisimpleRing.splitWedderburnAlgebraPresentation F A).degree i = 1 :=
  ⟨fun ⟨_, _, _, hS⟩ ↦
    hewittZuckerman_forward_split (IsSemisimpleRing.splitWedderburnAlgebraPresentation F A) hS,
    hewittZuckerman_converse⟩

end Converse

/-! ### Semigroup algebra structure of the immaculate algebra -/

section ImmaculateSemigroup

/-- Every immaculate algebra $\mathbb{C}\mathcal{I}_n$ has the structure of a finite semigroup
algebra $\mathbb{C}[S]$, deduced from the Hewitt--Zuckerman theorem via the degree-$1$ component
of vertical shape $(1^n) \vDash n$. -/
theorem immaculateAlgebra_is_semigroupAlgebra (n : ℕ) :
    ∃ (S : Type) (_ : Fintype S) (_ : Semigroup S),
      Nonempty (ImmaculateAlgebra n ≃ₙₐ[ℂ] MonoidAlgebra ℂ S) := by
  let eComp : Composition n ≃ Fin (Fintype.card (Composition n)) := Fintype.equivFin _
  let d : Fin (Fintype.card (Composition n)) → ℕ := fun i ↦ immaculateCount (eComp.symm i)
  let P : TauCeti.SplitWedderburnAlgebraPresentation ℂ (ImmaculateAlgebra n) :=
    { blockCount := Fintype.card (Composition n)
      degree := d
      instNeZeroDegree := fun i ↦ instNeZeroImmaculateCount (eComp.symm i)
      equiv := (immaculateAlgebraEquivPiFin n).trans
        (AlgEquiv.piCongrLeft' ℂ
          (fun α : Composition n ↦
            Matrix (Fin (immaculateCount α)) (Fin (immaculateCount α)) ℂ)
          eComp) }
  refine hewittZuckerman_converse_split P ⟨eComp (Composition.ones n), ?_⟩
  simp [P, d]

end ImmaculateSemigroup

end Papers.arxiv_2507_02539
