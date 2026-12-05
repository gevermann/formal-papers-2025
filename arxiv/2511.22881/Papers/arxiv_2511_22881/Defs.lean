module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Foivos Chnaras, Noah Kupinsky, "The
   Structure and Degrees of Polynomials Computing Square Roots $\mod p$", arXiv:2511.22881,
   https://arxiv.org/abs/2511.22881. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BlockDesign.DifferenceSet
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Core Definitions for Polynomials Computing Square Roots Modulo $p$

This module formalizes the foundational objects, sets, and algebraic operations for studying
polynomials in $\mathbb{F}_p[X]$ (`(ZMod p)[X]`) that compute square roots on the canonical set
`FiniteField.quadraticResidues (ZMod p)` of nonzero quadratic residues modulo an odd prime $p$,
following Chnaras and Kupinsky (`arXiv:2511.22881v1`), proved under standard Lean axioms.

## Main declarations

- `mem_quadraticResidues_zmod_iff_pow_eq_one`, `quadraticResidues_zmod_eq_image_pow_two_mul`,
  `nodal_quadraticResidues_zmod`: Euler-criterion characterization, generator parametrization, and
  nodal polynomial $\prod_{a \in S} (X - a) = X^{(p - 1)/2} - 1$ for
  $S = \mathrm{FiniteField.quadraticResidues}\ (\mathrm{ZMod}\ p)$.
- `ComputesSquareRootsOn`, `ComputesSquareRoots`: predicates asserting $f(a)^2 = a$ for all
  $a \in A$ (respectively, for all $a \in S$).
- `squareRootPolysOn`, `squareRootPolys`, `reducedSquareRootPolys`: the sets $\mathcal{F}_A$,
  $\mathcal{F} = \mathcal{F}_S$, and the finite set of canonical representatives of degree $< r$.
- `cosetSquares`, `treeSquares`: the Tonelli–Shanks cosets $S_i$ and dyadic tree subsets
  $S_i^k = \{a \in S : a^{2^k q} = \zeta^{2^k i}\}$.
- `gluingBasis`, `gluingPoly`, `tonelliShanksPoly`, `tonelliShanksPolys`: the Lagrange-type
  gluing formula and Tonelli–Shanks polynomial family.
- `SignVec`, `signCast`, `fourierSquareRootPoly`: sign vectors $E_d = \{\pm 1\}^d$ (modeled by
  `Fin d → ℤˣ`) and the unique degree-$< d$ polynomial interpolating $\varepsilon_n \tau^n$ at
  $(\tau^2)^n$.
- `signedHalfSum`, `signedHalfSumZeroSet`, `signedHalfSumJointZeroSet`: the $(d, k)$-signed half
  sums $H_{d,k}^{(\zeta)}(\varepsilon)$ and their vanishing sets $V_{d,k}^{(\zeta)}$,
  $V_{d,K}^{(\zeta)}$.
- `flipShift`, `flipShiftPerm`, `flipShiftIter`, `flipShiftGroup`, `flipShiftOrbit`,
  `flipShiftOrder`, `alternatingOrder`: the flip-shift permutation $\sigma$ on $E_d$, its integer
  iterates, cyclic subgroup, orbit, order $o(\varepsilon)$, and alternating order $a(\varepsilon)$.
- `IsPeriodicUpToSign`, `IsAlternatingPeriodic`: periodic-up-to-sign and alternating-periodic sign
  patterns on $E_r$.

## Source correspondence

- `main.tex:41–52` (`def: computes square roots`, `lem: f^2(x)-x divisible by prod`, trivial
  degree bounds)
- `main.tex:275–306`, `main.tex:426–428` (`eq: gluing Si`, `def: TS pol`)
- `main.tex:504–508`, `main.tex:551–556` (subgroup interpolation and $S_0$ square root)
- `main.tex:722–746`, `main.tex:829–850`, `main.tex:914–923`, `main.tex:1057–1070`,
  `main.tex:1876–1878`

## Formalization Notes

- For $p = 3$ ($r = 1$, $S = \{1\}$), the constant polynomial $f(X) = 1$ satisfies $f(1)^2 = 1$
  with $\deg f = 0 < \frac{3 - 1}{4} = \frac{1}{2}$, whereas $p - 1 \le 4 \cdot \deg f$ holds for
  every odd prime $p \ge 5$ (`sub_one_le_four_mul_natDegree`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2511_22881

open Polynomial Finset FiniteField

/-! ### Nonzero quadratic residues $S \subset \mathbb{F}_p$ and vanishing polynomial -/

/-- Existence of a primitive $(p - 1)$-st root of unity in `ZMod p` for any prime $p$. -/
theorem exists_primitiveRoot_sub_one (p : ℕ) [Fact p.Prime] :
    ∃ γ : ZMod p, IsPrimitiveRoot γ (p - 1) := by
  have hp_prime : p.Prime := Fact.out
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hg_prim : IsPrimitiveRoot g (p - 1) := by
    rw [IsPrimitiveRoot.iff_orderOf, orderOf_eq_card_of_forall_mem_zpowers hg,
      Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp_prime]
  exact ⟨(g : ZMod p), IsPrimitiveRoot.coe_units_iff.mpr hg_prim⟩

/-- Characterization of nonzero squares in $\mathbb{F}_p$ via Euler's criterion: for an odd prime
$p$, $a \in \mathrm{quadraticResidues}\ (\mathrm{ZMod}\ p)$ iff $a^{(p - 1) / 2} = 1$. -/
theorem mem_quadraticResidues_zmod_iff_pow_eq_one {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {a : ZMod p} :
    a ∈ quadraticResidues (ZMod p) ↔ a ^ ((p - 1) / 2) = 1 := by
  have hp_prime : p.Prime := Fact.out
  have hr_pos : 0 < (p - 1) / 2 := by
    have := hp_prime.two_le
    omega
  have hp_div : p / 2 = (p - 1) / 2 := by
    have hodd := hp_prime.eq_two_or_odd.resolve_left hp
    omega
  rw [mem_quadraticResidues_iff]
  constructor
  · rintro ⟨ha, hsq⟩
    rw [ZMod.euler_criterion p ha, hp_div] at hsq
    exact hsq
  · intro hpow
    have ha : a ≠ 0 := by
      rintro rfl
      rw [zero_pow hr_pos.ne'] at hpow
      exact zero_ne_one hpow
    refine ⟨ha, ?_⟩
    rw [ZMod.euler_criterion p ha, hp_div]
    exact hpow

/-- If $\gamma \in \mathbb{F}_p$ is a primitive $(p - 1)$-st root of unity, then
`quadraticResidues (ZMod p)` is the image of $\{0, \dots, \frac{p - 1}{2} - 1\}$ under
$n \mapsto \gamma^{2n}$. -/
theorem quadraticResidues_zmod_eq_image_pow_two_mul {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {γ : ZMod p} (hγ : IsPrimitiveRoot γ (p - 1)) :
    quadraticResidues (ZMod p) = (Finset.range ((p - 1) / 2)).image (fun n ↦ γ ^ (2 * n)) := by
  have hp_prime : p.Prime := Fact.out
  have hodd : p % 2 = 1 := hp_prime.eq_two_or_odd.resolve_left hp
  have hp_ge : 2 ≤ p := hp_prime.two_le
  have hr : 2 * ((p - 1) / 2) = p - 1 := by omega
  have hr_pos : 0 < (p - 1) / 2 := by omega
  have hζ : IsPrimitiveRoot (γ ^ 2) ((p - 1) / 2) := hγ.pow (by omega) hr.symm
  ext a
  rw [mem_quadraticResidues_zmod_iff_pow_eq_one hp, Finset.mem_image]
  constructor
  · intro ha
    have : NeZero ((p - 1) / 2) := ⟨hr_pos.ne'⟩
    obtain ⟨i, hi, rfl⟩ := hζ.eq_pow_of_pow_eq_one ha
    exact ⟨i, Finset.mem_range.mpr hi, by rw [← pow_mul]⟩
  · rintro ⟨n, -, rfl⟩
    rw [pow_mul, ← pow_mul, mul_comm n, pow_mul, hζ.pow_eq_one, one_pow]

/-- Every cyclic subgroup generated by a primitive $d$-th root of unity $\zeta$ over a domain has
vanishing polynomial $\prod_{n < d} (X - \zeta^n) = X^d - 1$. -/
theorem prod_X_sub_C_pow_primitiveRoot {R : Type*} [CommRing R] [IsDomain R] {ζ : R} {d : ℕ}
    (hd : 0 < d) (hζ : IsPrimitiveRoot ζ d) :
    ∏ n ∈ Finset.range d, (X - C (ζ ^ n)) = X ^ d - 1 := by
  classical
  let P : R[X] := ∏ n ∈ Finset.range d, (X - C (ζ ^ n))
  let Q : R[X] := X ^ d - C 1
  have hQ_eq : Q = X ^ d - 1 := by simp [Q]
  rw [← hQ_eq]
  have hP_monic : P.Monic := monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _
  have hQ_monic : Q.Monic := monic_X_pow_sub_C 1 hd.ne'
  have hP_deg : P.natDegree = d := by
    rw [natDegree_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _]
    have h1 : ∀ x ∈ Finset.range d, (X - C (ζ ^ x)).natDegree = 1 := fun x _ ↦ natDegree_X_sub_C _
    rw [Finset.sum_congr rfl h1]
    simp
  have hQ_deg : Q.natDegree = d := natDegree_X_pow_sub_C (n := d) (a := (1 : R))
  have hinj : Set.InjOn (ζ ^ ·) (Finset.range d) := hζ.injOn_pow
  let S : Finset R := (Finset.range d).image (ζ ^ ·)
  have hS_card : #S = d := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  by_contra hPQ_ne
  have hPQ : P - Q ≠ 0 := sub_ne_zero.mpr hPQ_ne
  have hdeg_lt : (P - Q).natDegree < d := by
    have hle : (P - Q).natDegree ≤ d := by
      calc (P - Q).natDegree ≤ max P.natDegree Q.natDegree := natDegree_sub_le P Q
        _ = d := by simp [hP_deg, hQ_deg]
    refine lt_of_le_of_ne hle fun h_eq ↦ ?_
    have hcoeff : (P - Q).coeff d = 0 := by
      have hPc : P.coeff d = 1 := by rw [← hP_deg]; exact hP_monic.coeff_natDegree
      have hQc : Q.coeff d = 1 := by rw [← hQ_deg]; exact hQ_monic.coeff_natDegree
      rw [coeff_sub, hPc, hQc, sub_self]
    exact leadingCoeff_ne_zero.mpr hPQ (by rw [leadingCoeff, h_eq, hcoeff])
  have heval : ∀ a ∈ S, (P - Q).eval a = 0 := by
    intro a ha
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp ha
    rw [eval_sub, sub_eq_zero]
    have h1 : P.eval (ζ ^ n) = 0 := by
      simp only [P, eval_prod, eval_sub, eval_X, eval_C]
      exact Finset.prod_eq_zero hn (sub_self _)
    have h2 : Q.eval (ζ ^ n) = 0 := by
      simp only [Q, eval_sub, eval_pow, eval_X, eval_C]
      rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, sub_self]
    rw [h1, h2]
  have hcard_le : d ≤ (P - Q).natDegree := by
    calc d = #S := hS_card.symm
      _ ≤ (P - Q).roots.card := by
        refine Multiset.card_le_card (Multiset.le_iff_subset S.nodup |>.mpr ?_)
        intro a ha
        exact (mem_roots hPQ).mpr (heval a ha)
      _ ≤ (P - Q).natDegree := Polynomial.card_roots' (P - Q)
  omega

/-- For an odd prime $p$, the nodal polynomial of `quadraticResidues (ZMod p)` is
$\prod_{a \in S} (X - a) = X^{(p - 1)/2} - 1$. -/
theorem nodal_quadraticResidues_zmod {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    Lagrange.nodal (quadraticResidues (ZMod p)) id = (X ^ ((p - 1) / 2) - 1 : (ZMod p)[X]) := by
  rw [Lagrange.nodal_eq]
  have hp_prime : p.Prime := Fact.out
  have hodd : p % 2 = 1 := hp_prime.eq_two_or_odd.resolve_left hp
  have hp_ge : 2 ≤ p := hp_prime.two_le
  obtain ⟨γ, hγ⟩ := exists_primitiveRoot_sub_one p
  have hr : 2 * ((p - 1) / 2) = p - 1 := by omega
  have hr_pos : 0 < (p - 1) / 2 := by omega
  have hζ : IsPrimitiveRoot (γ ^ 2) ((p - 1) / 2) := hγ.pow (by omega) hr.symm
  rw [quadraticResidues_zmod_eq_image_pow_two_mul hp hγ]
  have hfun : (fun n : ℕ ↦ γ ^ (2 * n)) = (fun n : ℕ ↦ (γ ^ 2) ^ n) := by
    ext n
    rw [pow_mul]
  rw [hfun, Finset.prod_image (by simpa [Finset.coe_range] using hζ.injOn_pow)]
  exact prod_X_sub_C_pow_primitiveRoot hr_pos hζ

/-! ### Polynomials computing square roots -/

/-- A polynomial $f \in R[X]$ computes square roots on a subset $A \subseteq R$ if $f(a)^2 = a$
for every $a \in A$. -/
def ComputesSquareRootsOn {R : Type*} [CommSemiring R] (A : Finset R) (f : R[X]) : Prop :=
  ∀ a ∈ A, f.eval a ^ 2 = a

theorem computesSquareRootsOn_def {R : Type*} [CommSemiring R] (A : Finset R) (f : R[X]) :
    ComputesSquareRootsOn A f ↔ ∀ a ∈ A, f.eval a ^ 2 = a := by
  rfl

@[simp, grind =]
theorem computesSquareRootsOn_iff {R : Type*} [CommSemiring R] {A : Finset R} {f : R[X]} :
    ComputesSquareRootsOn A f ↔ ∀ a ∈ A, f.eval a ^ 2 = a := by
  rfl

/-- A polynomial $f \in \mathbb{F}_p[X]$ computes square roots modulo a prime $p$ if $f(a)^2 = a$
for every nonzero quadratic residue $a \in \mathrm{quadraticResidues}\ (\mathrm{ZMod}\ p)$. -/
def ComputesSquareRoots {p : ℕ} [Fact p.Prime] (f : (ZMod p)[X]) : Prop :=
  ComputesSquareRootsOn (quadraticResidues (ZMod p)) f

theorem computesSquareRoots_def {p : ℕ} [Fact p.Prime] (f : (ZMod p)[X]) :
    ComputesSquareRoots f ↔ ComputesSquareRootsOn (quadraticResidues (ZMod p)) f := by
  rfl

@[simp, grind =]
theorem computesSquareRoots_iff {p : ℕ} [Fact p.Prime] {f : (ZMod p)[X]} :
    ComputesSquareRoots f ↔ ∀ a ∈ quadraticResidues (ZMod p), f.eval a ^ 2 = a := by
  rfl

/-- The set $\mathcal{F}_A$ of polynomials in $R[X]$ computing square roots on $A$. -/
def squareRootPolysOn {R : Type*} [CommSemiring R] (A : Finset R) : Set R[X] :=
  {f | ComputesSquareRootsOn A f}

@[simp, grind =]
theorem mem_squareRootPolysOn {R : Type*} [CommSemiring R] {A : Finset R} {f : R[X]} :
    f ∈ squareRootPolysOn A ↔ ComputesSquareRootsOn A f := by
  rfl

/-- The set $\mathcal{F} = \mathcal{F}_S$ of all polynomials in $\mathbb{F}_p[X]$ computing square
roots on `quadraticResidues (ZMod p)`. -/
def squareRootPolys (p : ℕ) [Fact p.Prime] : Set (ZMod p)[X] :=
  {f | ComputesSquareRoots f}

@[simp, grind =]
theorem mem_squareRootPolys {p : ℕ} [Fact p.Prime] {f : (ZMod p)[X]} :
    f ∈ squareRootPolys p ↔ ComputesSquareRoots f := by
  rfl

/-- No square-root polynomial on `quadraticResidues (ZMod p)` is the zero polynomial for a prime
$p$. -/
theorem ne_zero_of_computesSquareRoots {p : ℕ} [Fact p.Prime] {f : (ZMod p)[X]}
    (hf : ComputesSquareRoots f) : f ≠ 0 := by
  rintro rfl
  have h1 := hf 1 one_mem_quadraticResidues
  simp at h1

/-- The finite set of canonical square-root polynomials in $\mathcal{F}$ reduced modulo
$X^{(p - 1)/2} - 1$ (having degree strictly less than $\frac{p - 1}{2}$). -/
noncomputable def reducedSquareRootPolys (p : ℕ) [Fact p.Prime] : Finset (ZMod p)[X] := by
  classical
  exact ((Finset.univ : Finset (Fin ((p - 1) / 2) → ZMod p)).image fun c ↦
    ∑ i : Fin ((p - 1) / 2), C (c i) * X ^ (i : ℕ)).filter ComputesSquareRoots

@[simp]
theorem mem_reducedSquareRootPolys {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {f : (ZMod p)[X]} :
    f ∈ reducedSquareRootPolys p ↔ ComputesSquareRoots f ∧ f.natDegree < (p - 1) / 2 := by
  classical
  have hp_prime : p.Prime := Fact.out
  have hodd : p % 2 = 1 := hp_prime.eq_two_or_odd.resolve_left hp
  have hp_ge : 2 ≤ p := hp_prime.two_le
  have hr_pos : 0 < (p - 1) / 2 := by omega
  simp only [reducedSquareRootPolys, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨⟨c, rfl⟩, hf⟩
    refine ⟨hf, ?_⟩
    refine lt_of_le_of_lt (natDegree_sum_le _ _) ?_
    rw [Finset.fold_max_lt]
    refine ⟨hr_pos, fun i _ ↦ ?_⟩
    exact lt_of_le_of_lt (natDegree_C_mul_X_pow_le (c i) (i : ℕ)) i.isLt
  · rintro ⟨hf, hlt⟩
    refine ⟨⟨fun i ↦ f.coeff i, ?_⟩, hf⟩
    ext k
    rw [← lcoeff_apply, map_sum]
    simp only [lcoeff_apply]
    by_cases hk : k < (p - 1) / 2
    · rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp
      · intro b _ hb
        have hbk : k ≠ (b : ℕ) := fun h ↦ hb (Fin.ext h.symm)
        simp [coeff_C_mul, coeff_X_pow, hbk]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    · rw [Finset.sum_eq_zero]
      · exact (coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hlt (not_lt.mp hk))).symm
      · intro b _
        have hbk : k ≠ (b : ℕ) := by omega
        simp [coeff_C_mul, coeff_X_pow, hbk]

/-- Over a field $F$, if $f$ computes square roots on $A \subseteq F$, then the nodal polynomial
$\prod_{a \in A} (X - a)$ divides $f(X)^2 - X$. -/
theorem prod_X_sub_C_dvd_sq_sub_X {F : Type*} [Field F] {A : Finset F} {f : F[X]}
    (hf : ComputesSquareRootsOn A f) :
    (∏ a ∈ A, (X - C a)) ∣ (f ^ 2 - X) := by
  classical
  induction A using Finset.induction with
  | empty => simp
  | insert b B hb ih =>
    rw [Finset.prod_insert hb]
    have hB : ComputesSquareRootsOn B f := fun a ha ↦ hf a (Finset.mem_insert_of_mem ha)
    have hdvdB := ih hB
    have hroot : (f ^ 2 - X).IsRoot b := by
      simp [IsRoot, hf b (Finset.mem_insert_self b B)]
    have hdvd_b : (X - C b) ∣ (f ^ 2 - X) := dvd_iff_isRoot.mpr hroot
    have hcop : IsCoprime (X - C b) (∏ a ∈ B, (X - C a)) := by
      refine IsCoprime.prod_right fun a ha ↦ ?_
      have hba : b - a ≠ 0 := sub_ne_zero.mpr fun h ↦ hb (h ▸ ha)
      refine ⟨-C (b - a)⁻¹, C (b - a)⁻¹, ?_⟩
      calc -C (b - a)⁻¹ * (X - C b) + C (b - a)⁻¹ * (X - C a)
          = C (b - a)⁻¹ * ((X - C a) - (X - C b)) := by ring
        _ = C (b - a)⁻¹ * C (b - a) := by rw [sub_sub_sub_cancel_left, ← C_sub]
        _ = 1 := by rw [← C_mul, inv_mul_cancel₀ hba, C_1]
    exact hcop.mul_dvd hdvd_b hdvdB

/-- For any odd prime $p$ and $f \in \mathcal{F}$, $X^{(p - 1)/2} - 1$ divides $f(X)^2 - X$. -/
theorem X_pow_sub_one_dvd_sq_sub_X {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {f : (ZMod p)[X]}
    (hf : ComputesSquareRoots f) :
    (X ^ ((p - 1) / 2) - 1 : (ZMod p)[X]) ∣ (f ^ 2 - X) := by
  rw [← nodal_quadraticResidues_zmod hp, Lagrange.nodal_eq]
  exact prod_X_sub_C_dvd_sq_sub_X hf

/-- For every odd prime $p \ge 5$ and every polynomial $f \in \mathbb{F}_p[X]$ computing square
roots on `quadraticResidues (ZMod p)`, $p - 1 \le 4 \cdot \deg f$. -/
theorem sub_one_le_four_mul_natDegree {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) {f : (ZMod p)[X]}
    (hf : ComputesSquareRoots f) :
    p - 1 ≤ 4 * f.natDegree := by
  have hp2 : p ≠ 2 := by omega
  have hp_prime : p.Prime := Fact.out
  have hodd : p % 2 = 1 := hp_prime.eq_two_or_odd.resolve_left hp2
  have hdvd := X_pow_sub_one_dvd_sq_sub_X hp2 hf
  have hf_ne : f ≠ 0 := ne_zero_of_computesSquareRoots hf
  have hne : f ^ 2 - X ≠ 0 := by
    intro h0
    have hsq : f ^ 2 = X := sub_eq_zero.mp h0
    have hdeg := congrArg natDegree hsq
    rw [sq, natDegree_mul hf_ne hf_ne, natDegree_X] at hdeg
    omega
  have hdeg_dvd := natDegree_le_of_dvd hdvd hne
  have hXdeg : (X ^ ((p - 1) / 2) - 1 : (ZMod p)[X]).natDegree = (p - 1) / 2 := by
    simpa using (natDegree_X_pow_sub_C (R := ZMod p) (n := (p - 1) / 2) (a := 1))
  rw [hXdeg] at hdeg_dvd
  by_cases hf0 : f.natDegree = 0
  · obtain ⟨c, rfl⟩ := natDegree_eq_zero.mp hf0
    have hcard : 1 < #(quadraticResidues (ZMod p)) := by
      rw [card_quadraticResidues_zmod hp2]
      omega
    obtain ⟨a, b, ha, hb, hab⟩ := Finset.one_lt_card_iff.mp hcard
    have ha' := hf a ha
    have hb' := hf b hb
    simp only [eval_C] at ha' hb'
    exact False.elim (hab (ha'.symm.trans hb'))
  · have hdeg2 : (f ^ 2 - X).natDegree ≤ 2 * f.natDegree := by
      calc (f ^ 2 - X).natDegree ≤ max (f ^ 2).natDegree X.natDegree := natDegree_sub_le _ _
        _ ≤ max (2 * f.natDegree) 1 := max_le_max natDegree_pow_le (le_of_eq natDegree_X)
        _ = 2 * f.natDegree := max_eq_left (by omega)
    omega

/-! ### Tonelli–Shanks subsets $S_i$, tree varieties $S_i^k$, and gluing polynomials -/

/-- For a prime $p$, exponent $q$, and $\zeta \in \mathbb{F}_p$, the coset
$S_i = \{a \in S : a^q = \zeta^i\}$ of nonzero quadratic residues modulo $p$. -/
def cosetSquares (p q : ℕ) [Fact p.Prime] (ζ : ZMod p) (i : ℕ) : Finset (ZMod p) :=
  (quadraticResidues (ZMod p)).filter fun a ↦ a ^ q = ζ ^ i

theorem cosetSquares_def (p q : ℕ) [Fact p.Prime] (ζ : ZMod p) (i : ℕ) :
    cosetSquares p q ζ i = (quadraticResidues (ZMod p)).filter fun a ↦ a ^ q = ζ ^ i := by
  rfl

@[simp, grind =]
theorem mem_cosetSquares {p q : ℕ} [Fact p.Prime] {ζ : ZMod p} {i : ℕ} {a : ZMod p} :
    a ∈ cosetSquares p q ζ i ↔ a ∈ quadraticResidues (ZMod p) ∧ a ^ q = ζ ^ i := by
  simp [cosetSquares]

/-- The level-$k$ dyadic tree subset $S_i^k = \{a \in S : a^{2^k q} = \zeta^{2^k i}\}$ of nonzero
quadratic residues modulo $p$, satisfying $S_i^0 = S_i$. -/
def treeSquares (p q : ℕ) [Fact p.Prime] (ζ : ZMod p) (k i : ℕ) : Finset (ZMod p) :=
  (quadraticResidues (ZMod p)).filter fun a ↦ a ^ (2 ^ k * q) = ζ ^ (2 ^ k * i)

theorem treeSquares_def (p q : ℕ) [Fact p.Prime] (ζ : ZMod p) (k i : ℕ) :
    treeSquares p q ζ k i =
      (quadraticResidues (ZMod p)).filter fun a ↦ a ^ (2 ^ k * q) = ζ ^ (2 ^ k * i) := by
  rfl

@[simp, grind =]
theorem mem_treeSquares {p q : ℕ} [Fact p.Prime] {ζ : ZMod p} {k i : ℕ} {a : ZMod p} :
    a ∈ treeSquares p q ζ k i ↔
      a ∈ quadraticResidues (ZMod p) ∧ a ^ (2 ^ k * q) = ζ ^ (2 ^ k * i) := by
  simp [treeSquares]

@[simp]
theorem treeSquares_zero (p q : ℕ) [Fact p.Prime] (ζ : ZMod p) (i : ℕ) :
    treeSquares p q ζ 0 i = cosetSquares p q ζ i := by
  simp [treeSquares, cosetSquares]

/-- The $k$-th Lagrange-type gluing factor
$E_k(X) = \prod_{0 \le i < d,\, i \ne k} \frac{X^q - \zeta^i}{\zeta^k - \zeta^i}$. -/
noncomputable def gluingBasis {p : ℕ} (d q : ℕ) (ζ : ZMod p) (k : ℕ) : (ZMod p)[X] :=
  ∏ i ∈ (Finset.range d).erase k, C ((ζ ^ k - ζ ^ i)⁻¹) * (X ^ q - C (ζ ^ i))

theorem gluingBasis_def {p : ℕ} (d q : ℕ) (ζ : ZMod p) (k : ℕ) :
    gluingBasis d q ζ k =
      ∏ i ∈ (Finset.range d).erase k, C ((ζ ^ k - ζ ^ i)⁻¹) * (X ^ q - C (ζ ^ i)) := by
  rfl

/-- Polynomial gluing operator $\sum_{k=0}^{d-1} f_k(X) E_k(X)$ combining a family
$(f_k)_{0 \le k < d}$ across the cosets $S_k$. -/
noncomputable def gluingPoly {p : ℕ} (d q : ℕ) (ζ : ZMod p) (f : ℕ → (ZMod p)[X]) : (ZMod p)[X] :=
  ∑ k ∈ Finset.range d, f k * gluingBasis d q ζ k

theorem gluingPoly_def {p : ℕ} (d q : ℕ) (ζ : ZMod p) (f : ℕ → (ZMod p)[X]) :
    gluingPoly d q ζ f = ∑ k ∈ Finset.range d, f k * gluingBasis d q ζ k := by
  rfl

/-! ### Sign vectors $E_d = \{\pm 1\}^d$, Tonelli–Shanks polynomials, and signed half sums -/

/-- The space $E_d = \{\pm 1\}^d$ of sign vectors of length $d$, represented canonically via
`Fin d → ℤˣ`. -/
abbrev SignVec (d : ℕ) : Type := Fin d → ℤˣ

/-- Cast a unit sign $u \in \{\pm 1\} = \mathbb{Z}^\times$ into any ring $R$. -/
def signCast {R : Type*} [Ring R] (u : ℤˣ) : R :=
  ((u : ℤ) : R)

@[simp, grind =]
theorem signCast_one {R : Type*} [Ring R] : signCast (1 : ℤˣ) = (1 : R) := by
  simp [signCast]

theorem signCast_neg_one {R : Type*} [Ring R] : signCast (-1 : ℤˣ) = (-1 : R) := by
  simp [signCast]

@[simp, grind =]
theorem signCast_neg {R : Type*} [Ring R] (u : ℤˣ) : signCast (-u) = -(signCast u : R) := by
  simp [signCast]

@[simp, grind =]
theorem signCast_mul {R : Type*} [Ring R] (u v : ℤˣ) :
    signCast (u * v) = (signCast u : R) * signCast v := by
  simp [signCast]

@[simp, grind =]
theorem signCast_sq {R : Type*} [Ring R] (u : ℤˣ) : (signCast u : R) ^ 2 = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

theorem signCast_eq_one_or_neg_one {R : Type*} [Ring R] (u : ℤˣ) :
    (signCast u : R) = 1 ∨ (signCast u : R) = -1 := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact Or.inl (by simp)
  · exact Or.inr (by simp)

/-- When $2 \ne 0$ in a ring $R$, `signCast : ℤˣ → R` is injective. -/
theorem signCast_injective {R : Type*} [Ring R] (hchar : (2 : R) ≠ 0) :
    Function.Injective (signCast (R := R)) := by
  intro u v huv
  rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl
  · rfl
  · exfalso
    simp only [signCast_one, signCast_neg_one] at huv
    apply hchar
    have h1 : (1 : R) + 1 = 0 := by
      calc (1 : R) + 1 = -1 + 1 := by rw [← huv]
        _ = 0 := neg_add_cancel 1
    simpa [one_add_one_eq_two] using h1
  · exfalso
    simp only [signCast_one, signCast_neg_one] at huv
    apply hchar
    have h1 : (1 : R) + 1 = 0 := by
      calc (1 : R) + 1 = -1 + 1 := by rw [huv]
        _ = 0 := neg_add_cancel 1
    simpa [one_add_one_eq_two] using h1
  · rfl

/-- The minimal monomial representative $f_k(X) = \tau^{-k} X^{(q + 1)/2}$ on $S_k$, where
$\tau \in \mathbb{F}_p$ satisfies $\tau^2 = \zeta$. -/
noncomputable def minimalCosetPoly {p : ℕ} (q : ℕ) (τ : ZMod p) (k : ℕ) : (ZMod p)[X] :=
  C (τ⁻¹ ^ k) * X ^ ((q + 1) / 2)

theorem minimalCosetPoly_def {p : ℕ} (q : ℕ) (τ : ZMod p) (k : ℕ) :
    minimalCosetPoly q τ k = C (τ⁻¹ ^ k) * X ^ ((q + 1) / 2) := by
  rfl

/-- The Tonelli–Shanks polynomial attached to a sign choice $h \in E_{2^{s - 1}}$, gluing
$h_k \tau^{-k} X^{(q + 1)/2}$ across the cosets $S_k$ for $\zeta = \tau^2$. -/
noncomputable def tonelliShanksPoly {p : ℕ} (s q : ℕ) (τ : ZMod p) (h : SignVec (2 ^ (s - 1))) :
    (ZMod p)[X] :=
  ∑ k : Fin (2 ^ (s - 1)),
    C (signCast (h k)) * minimalCosetPoly q τ k * gluingBasis (2 ^ (s - 1)) q (τ ^ 2) k

theorem tonelliShanksPoly_def {p : ℕ} (s q : ℕ) (τ : ZMod p) (h : SignVec (2 ^ (s - 1))) :
    tonelliShanksPoly s q τ h =
      ∑ k : Fin (2 ^ (s - 1)),
        C (signCast (h k)) * minimalCosetPoly q τ k * gluingBasis (2 ^ (s - 1)) q (τ ^ 2) k := by
  rfl

/-- The finite set of all Tonelli–Shanks polynomials for $(p, s, q, \tau)$. -/
noncomputable def tonelliShanksPolys (p s q : ℕ) (τ : ZMod p) : Finset (ZMod p)[X] := by
  classical
  exact (Finset.univ : Finset (SignVec (2 ^ (s - 1)))).image (tonelliShanksPoly s q τ)

@[simp]
theorem mem_tonelliShanksPolys {p s q : ℕ} {τ : ZMod p} {f : (ZMod p)[X]} :
    f ∈ tonelliShanksPolys p s q τ ↔
      ∃ h : SignVec (2 ^ (s - 1)), tonelliShanksPoly s q τ h = f := by
  classical
  simp [tonelliShanksPolys]

/-- The Lagrange interpolant of degree $< d$ sending $(\tau^2)^n \mapsto \varepsilon_n \tau^n$ for
$0 \le n < d$. -/
noncomputable def fourierSquareRootPoly {p d : ℕ} [Fact p.Prime] (τ : ZMod p) (ε : SignVec d) :
    (ZMod p)[X] :=
  Lagrange.interpolate Finset.univ (fun n : Fin d ↦ (τ ^ 2) ^ (n : ℕ))
    (fun n : Fin d ↦ signCast (ε n) * τ ^ (n : ℕ))

theorem fourierSquareRootPoly_def {p d : ℕ} [Fact p.Prime] (τ : ZMod p) (ε : SignVec d) :
    fourierSquareRootPoly τ ε =
      Lagrange.interpolate Finset.univ (fun n : Fin d ↦ (τ ^ 2) ^ (n : ℕ))
        (fun n : Fin d ↦ signCast (ε n) * τ ^ (n : ℕ)) := by
  rfl

/-- The $(d, k)$-signed half sum
$H_{d,k}^{(\zeta)}(\varepsilon) = \sum_{n=0}^{d-1} \varepsilon_n \zeta^{n k}$ for $k \in \mathbb{Z}$
and $\zeta \in R^\times$. -/
def signedHalfSum {R : Type*} [CommRing R] {d : ℕ} (ζ : Rˣ) (k : ℤ) (ε : SignVec d) : R :=
  ∑ n : Fin d, signCast (ε n) * ((ζ ^ ((n : ℕ) * k : ℤ) : Rˣ) : R)

theorem signedHalfSum_def {R : Type*} [CommRing R] {d : ℕ} (ζ : Rˣ) (k : ℤ) (ε : SignVec d) :
    signedHalfSum ζ k ε =
      ∑ n : Fin d, signCast (ε n) * ((ζ ^ ((n : ℕ) * k : ℤ) : Rˣ) : R) := by
  rfl

/-- The vanishing set $V_{d,k}^{(\zeta)} = \{\varepsilon \in E_d :
H_{d,k}^{(\zeta)}(\varepsilon) = 0\}$ in `SignVec d`. -/
def signedHalfSumZeroSet {p : ℕ} (d : ℕ) (ζ : (ZMod p)ˣ) (k : ℤ) : Finset (SignVec d) :=
  (Finset.univ : Finset (SignVec d)).filter fun ε ↦ signedHalfSum ζ k ε = 0

@[simp, grind =]
theorem mem_signedHalfSumZeroSet {p d : ℕ} {ζ : (ZMod p)ˣ} {k : ℤ} {ε : SignVec d} :
    ε ∈ signedHalfSumZeroSet d ζ k ↔ signedHalfSum ζ k ε = 0 := by
  simp [signedHalfSumZeroSet]

/-- The joint vanishing set $V_{d,K}^{(\zeta)} = \{\varepsilon \in E_d : \forall k \in K,\,
H_{d,k}^{(\zeta)}(\varepsilon) = 0\}$ in `SignVec d`. -/
noncomputable def signedHalfSumJointZeroSet {p : ℕ} (d : ℕ) (ζ : (ZMod p)ˣ) (K : Set ℤ) :
    Finset (SignVec d) := by
  classical
  exact (Finset.univ : Finset (SignVec d)).filter fun ε ↦ ∀ k ∈ K, signedHalfSum ζ k ε = 0

@[simp, grind =]
theorem mem_signedHalfSumJointZeroSet {p d : ℕ} {ζ : (ZMod p)ˣ} {K : Set ℤ} {ε : SignVec d} :
    ε ∈ signedHalfSumJointZeroSet d ζ K ↔ ∀ k ∈ K, signedHalfSum ζ k ε = 0 := by
  classical
  simp [signedHalfSumJointZeroSet]

/-! ### Flip shifts and alternating order -/

/-- The flip-shift map $\sigma : E_d \to E_d$ sending
$(\varepsilon_0, \dots, \varepsilon_{d-1}) \mapsto
(\varepsilon_1, \dots, \varepsilon_{d-1}, -\varepsilon_0)$. -/
def flipShift {d : ℕ} (ε : SignVec d) : SignVec d :=
  fun i ↦
    if h : (i : ℕ) + 1 < d then
      ε ⟨(i : ℕ) + 1, h⟩
    else
      -ε ⟨0, i.pos⟩

theorem flipShift_def {d : ℕ} (ε : SignVec d) (i : Fin d) :
    flipShift ε i = if h : (i : ℕ) + 1 < d then ε ⟨(i : ℕ) + 1, h⟩ else -ε ⟨0, i.pos⟩ := by
  rfl

/-- Explicit integer-iterate formula
$\sigma^n(\varepsilon)_i = (-1)^{\lfloor (i + n) / d \rfloor} \varepsilon_{(i + n) \bmod d}$ on
`SignVec d`. -/
def flipShiftIter {d : ℕ} (n : ℤ) (ε : SignVec d) : SignVec d :=
  fun i ↦
    let hd : (0 : ℤ) < d := Nat.cast_pos.mpr i.pos
    (-1 : ℤˣ) ^ (((i : ℕ) : ℤ) + n).ediv d *
      ε ⟨(((i : ℕ) : ℤ) + n).emod d |>.toNat, by
        have hmod_lt : (((i : ℕ) : ℤ) + n).emod d < d := Int.emod_lt_of_pos _ hd
        have hmod_nonneg : 0 ≤ (((i : ℕ) : ℤ) + n).emod d := Int.emod_nonneg _ hd.ne'
        omega⟩

theorem flipShiftIter_def {d : ℕ} (n : ℤ) (ε : SignVec d) (i : Fin d) :
    flipShiftIter n ε i =
      (-1 : ℤˣ) ^ (((i : ℕ) : ℤ) + n).ediv d *
        ε ⟨(((i : ℕ) : ℤ) + n).emod d |>.toNat, by
          have hd : (0 : ℤ) < d := Nat.cast_pos.mpr i.pos
          have hmod_lt : (((i : ℕ) : ℤ) + n).emod d < d := Int.emod_lt_of_pos _ hd
          have hmod_nonneg : 0 ≤ (((i : ℕ) : ℤ) + n).emod d := Int.emod_nonneg _ hd.ne'
          omega⟩ := by
  rfl

/-- Inverse of `flipShift`, sending
$\varepsilon \mapsto (-\varepsilon_{d-1}, \varepsilon_0, \dots, \varepsilon_{d-2})$. -/
def flipShiftInv {d : ℕ} (ε : SignVec d) : SignVec d :=
  fun i ↦
    if (i : ℕ) = 0 then
      -ε ⟨d - 1, Nat.sub_lt i.pos Nat.one_pos⟩
    else
      ε ⟨(i : ℕ) - 1, by omega⟩

/-- `flipShift` bundled as a permutation `Equiv.Perm (SignVec d)`. -/
def flipShiftPerm (d : ℕ) : Equiv.Perm (SignVec d) where
  toFun := flipShift
  invFun := flipShiftInv
  left_inv ε := by
    ext i
    simp only [flipShift, flipShiftInv]
    split_ifs with h0 hlast hlt
    · exfalso
      have := i.pos
      omega
    · simp only [neg_neg]
      congr 2
      exact Fin.ext h0.symm
    · congr 2
      apply Fin.ext
      dsimp
      omega
    · exfalso
      have := i.isLt
      omega
  right_inv ε := by
    ext i
    simp only [flipShift]
    split_ifs with hlt
    · simp [flipShiftInv]
    · simp only [flipShiftInv, ↓reduceIte, neg_neg]
      congr 2
      apply Fin.ext
      dsimp
      have := i.isLt
      omega

@[simp]
theorem flipShiftPerm_apply {d : ℕ} (ε : SignVec d) :
    flipShiftPerm d ε = flipShift ε := by
  rfl

/-- The cyclic subgroup $C_\sigma = \langle \sigma \rangle \le \mathrm{Perm}(E_d)$ generated by the
flip-shift permutation. -/
def flipShiftGroup (d : ℕ) : Subgroup (Equiv.Perm (SignVec d)) :=
  Subgroup.zpowers (flipShiftPerm d)

theorem flipShiftGroup_def (d : ℕ) :
    flipShiftGroup d = Subgroup.zpowers (flipShiftPerm d) := by
  rfl

/-- The orbit $\mathcal{O}_\varepsilon = \{\sigma^n(\varepsilon) : n \in \mathbb{Z}\}$ of
$\varepsilon \in E_d$ under `flipShiftPerm`. -/
noncomputable def flipShiftOrbit {d : ℕ} (ε : SignVec d) : Finset (SignVec d) := by
  classical
  exact (Finset.univ : Finset (SignVec d)).filter fun δ ↦ ∃ n : ℤ, (flipShiftPerm d ^ n) ε = δ

@[simp, grind =]
theorem mem_flipShiftOrbit {d : ℕ} {ε δ : SignVec d} :
    δ ∈ flipShiftOrbit ε ↔ ∃ n : ℤ, (flipShiftPerm d ^ n) ε = δ := by
  classical
  simp [flipShiftOrbit]

/-- The flip-shift orbit order $o(\varepsilon) = |\mathcal{O}_\varepsilon|$. -/
noncomputable def flipShiftOrder {d : ℕ} (ε : SignVec d) : ℕ :=
  #(flipShiftOrbit ε)

theorem flipShiftOrder_def {d : ℕ} (ε : SignVec d) :
    flipShiftOrder ε = #(flipShiftOrbit ε) := by
  rfl

/-- The alternating order $a(\varepsilon) = \frac{|\mathcal{O}_\varepsilon|}{2}$. -/
noncomputable def alternatingOrder {d : ℕ} (ε : SignVec d) : ℕ :=
  flipShiftOrder ε / 2

theorem alternatingOrder_def {d : ℕ} (ε : SignVec d) :
    alternatingOrder ε = flipShiftOrder ε / 2 := by
  rfl

/-! ### Periodic-up-to-sign and alternating-periodic sign vectors -/

/-- A sign vector $\varepsilon \in E_r$ is $d$-periodic up to sign with associated block signs
$\delta \in E_{r/d}$ if $d \mid r$, $0 < d$, and $\varepsilon_{d x + y} = \delta_x \varepsilon_y$
for all $0 \le x < r / d$ and $0 \le y < d$. -/
def IsPeriodicUpToSign {r : ℕ} (d : ℕ) (δ : SignVec (r / d)) (ε : SignVec r) : Prop :=
  d ∣ r ∧ 0 < d ∧ ∀ (x : Fin (r / d)) (y : Fin d) (hxy : d * (x : ℕ) + (y : ℕ) < r),
    ε ⟨d * (x : ℕ) + (y : ℕ), hxy⟩ = δ x * ε ⟨(y : ℕ), lt_of_le_of_lt (Nat.le_add_left _ _) hxy⟩

theorem isPeriodicUpToSign_def {r : ℕ} (d : ℕ) (δ : SignVec (r / d)) (ε : SignVec r) :
    IsPeriodicUpToSign d δ ε ↔
      d ∣ r ∧ 0 < d ∧ ∀ (x : Fin (r / d)) (y : Fin d) (hxy : d * (x : ℕ) + (y : ℕ) < r),
        ε ⟨d * (x : ℕ) + (y : ℕ), hxy⟩ =
          δ x * ε ⟨(y : ℕ), lt_of_le_of_lt (Nat.le_add_left _ _) hxy⟩ := by
  rfl

/-- A sign vector $\varepsilon \in E_r$ is alternating periodic of order $d$ if $d \mid r$,
$0 < d$, and $\varepsilon_{d x + y} = (-1)^x \varepsilon_y$ for all $0 \le x < r / d$ and
$0 \le y < d$. -/
def IsAlternatingPeriodic {r : ℕ} (d : ℕ) (ε : SignVec r) : Prop :=
  IsPeriodicUpToSign d (fun x ↦ (-1 : ℤˣ) ^ (x : ℕ)) ε

theorem isAlternatingPeriodic_def {r : ℕ} (d : ℕ) (ε : SignVec r) :
    IsAlternatingPeriodic d ε ↔ IsPeriodicUpToSign d (fun x ↦ (-1 : ℤˣ) ^ (x : ℕ)) ε := by
  rfl

end Papers.arxiv_2511_22881
