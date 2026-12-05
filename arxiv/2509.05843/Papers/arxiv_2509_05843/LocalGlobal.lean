module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Adarbeh, Mohammad Saleh,
   "Uniformly S-pseudo-injective modules", arXiv:2509.05843, https://arxiv.org/abs/2509.05843v3.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2509_05843/README.md.
-/

public import Papers.arxiv_2509_05843.PseudoInjective

/-!
# Prime-Ideal Local-Global Criteria for Pseudo-Injective Modules (`arXiv:2509.05843`)

Formalization of the prime-ideal specialization ($u$-$\mathfrak{p}$-pseudo-injective modules),
Example 2.10, the maximal- and prime-ideal local-global criterion for classical
pseudo-injectivity (Proposition 2.11), its three-way equivalence over rings
whose pseudo-injective modules are quasi-injective (Proposition 2.12, lines 214--228), the
binary-square equivalence, and the Boolean-ring counterexample refuting the single-module converse
and answering Question 3.10 negatively from Mohammad Adarbeh and Mohammad Saleh,
*Uniformly-$S$-pseudo-injective modules*, `arXiv:2509.05843` (`2026-02-04`, `v3`;
`uSpseudoInj__2_.tex`, lines 196--228 and 400--404).

## Main declarations

All declarations below live in `namespace Papers.arxiv_2509_05843`:

- `isUPPseudoInjective_zmod_two_prod_span_two`, `not_isUSInjective_zmod_two_prod_span_two`,
  `isUPPseudoInjective_and_not_isUSInjective_zmod_two_prod`,
  `exists_isMaximal_isUPPseudoInjective_zmod_two_prod`: separating maximal-ideal witnesses on
  $\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$ over $\mathbb{Z}$ at
  $\mathfrak{m} = (2)$ (Example 2.10).
- `isPseudoInjective_of_forall_isMaximal_isUPPseudoInjective`,
  `isPseudoInjective_of_forall_isPrime_isUPPseudoInjective`,
  `isPseudoInjective_prod_iff_forall_isMaximal_isUPPseudoInjective`: maximal- and prime-ideal
  local-global descent to classical pseudo-injectivity (Proposition 2.11)
  and binary-square equivalence.
- `isPseudoInjective_local_tfae_of_forall_isPseudoInjective_isQuasiInjective`,
  `isPseudoInjective_iff_forall_isPrime_isUPPseudoInjective_of_forall`,
  `isPseudoInjective_iff_forall_isMaximal_isUPPseudoInjective_of_forall`,
  `forall_isPseudoInjective_isQuasiInjective_of_isSemisimpleRing`,
  `forall_isPseudoInjective_isQuasiInjective_rat`: three-way local equivalence when all
  pseudo-injective $R$-modules are quasi-injective (Proposition 2.12, lines 214--228) and
  non-vacuity witnesses over semisimple rings and $\mathbb{Q}$.
- `exists_isPseudoInjective_and_not_isUPPseudoInjective`,
  `exists_isPseudoInjective_not_isQuasiInjective_and_not_isUPPseudoInjective`: Boolean-ring
  sharpness counterexample refuting the single-module converse and answering Question 3.10
  (lines 402--404) in the negative.

## Source correspondence

- `uSpseudoInj__2_.tex`, Section 2 (`\label{d}`, lines 196--228)
  and Section 3 (lines 400--404):
  - Prime-ideal specialization (`IsUPPseudoInjective`, defined in
    `Papers.arxiv_2509_05843.Defs`, line 196) and Example 2.10 (`\label{ex3}`, lines 198--200):
    `isUPPseudoInjective_zmod_two_prod_span_two`,
    `not_isUSInjective_zmod_two_prod_span_two`,
    `isUPPseudoInjective_and_not_isUSInjective_zmod_two_prod`,
    `exists_isMaximal_isUPPseudoInjective_zmod_two_prod`.
  - Proposition 2.11 (`\label{proplocal}`, lines 204--210) and binary-square equivalence:
    `isPseudoInjective_of_forall_isMaximal_isUPPseudoInjective`,
    `isPseudoInjective_of_forall_isPrime_isUPPseudoInjective`,
    `isPseudoInjective_prod_iff_forall_isMaximal_isUPPseudoInjective`.
  - Proposition 2.12 (lines 214--228):
    `isPseudoInjective_local_tfae_of_forall_isPseudoInjective_isQuasiInjective`,
    `isPseudoInjective_iff_forall_isPrime_isUPPseudoInjective_of_forall`,
    `isPseudoInjective_iff_forall_isMaximal_isUPPseudoInjective_of_forall`,
    `forall_isPseudoInjective_isQuasiInjective_of_isSemisimpleRing`,
    `forall_isPseudoInjective_isQuasiInjective_rat`.
  - Question 3.10 (lines 402--404) and single-module sharpness counterexample:
    `exists_isPseudoInjective_and_not_isUPPseudoInjective`,
    `exists_isPseudoInjective_not_isQuasiInjective_and_not_isUPPseudoInjective`.

## Formalization Notes

None.
-/

public section

universe u

namespace Papers.arxiv_2509_05843

open Module LinearMap

/-! ### 1. Separating Maximal-Ideal Witnesses on `ZMod 2 × ZMod 2` -/

/-- Example 2.10 (`\label{ex3}`, lines 198--200): with respect to the maximal ideal `(2)` of `ℤ`,
`ZMod 2 × ZMod 2` is `u`-`(2)`-pseudo-injective over `ℤ`. -/
theorem isUPPseudoInjective_zmod_two_prod_span_two :
    IsUPPseudoInjective ℤ (Ideal.span {(2 : ℤ)}) (ZMod 2 × ZMod 2) :=
  isUPPseudoInjective_iff.mpr
    (isUSQuasiInjective_iff_isUSPseudoInjective_prod.mp isUSQuasiInjective_zmod_two_span_two)

/-- With respect to `S = (Ideal.span {(2 : ℤ)}).primeCompl`, `ZMod 2 × ZMod 2` is not
`u`-`S`-injective over `ℤ`. -/
theorem not_isUSInjective_zmod_two_prod_span_two :
    ¬ IsUSInjective ℤ (Ideal.span {(2 : ℤ)}).primeCompl (ZMod 2 × ZMod 2) := fun h ↦
  not_isUSInjective_zmod_two_span_two (isUSInjective_prod_iff.mp h).1

/-- Explicit maximal-ideal witness on `𝔪 = Ideal.span {(2 : ℤ)}`: `ZMod 2 × ZMod 2` is
`u`-`𝔪`-pseudo-injective over `ℤ` while failing to be `u`-`(ℤ \ 𝔪)`-injective. -/
theorem isUPPseudoInjective_and_not_isUSInjective_zmod_two_prod :
    (Ideal.span {(2 : ℤ)}).IsMaximal ∧
      (0 : ℤ) ∉ (Ideal.span {(2 : ℤ)}).primeCompl ∧
      Module.IsUSQuasiInjective ℤ (Ideal.span {(2 : ℤ)}).primeCompl (ZMod 2) ∧
      ¬ IsUSInjective ℤ (Ideal.span {(2 : ℤ)}).primeCompl (ZMod 2) ∧
      IsUPPseudoInjective ℤ (Ideal.span {(2 : ℤ)}) (ZMod 2 × ZMod 2) ∧
      ¬ IsUSInjective ℤ (Ideal.span {(2 : ℤ)}).primeCompl (ZMod 2 × ZMod 2) :=
  ⟨Ideal.isMaximal_span_two_int, fun h0 ↦ h0 (Ideal.zero_mem _),
    isUSQuasiInjective_zmod_two_span_two, not_isUSInjective_zmod_two_span_two,
    isUPPseudoInjective_zmod_two_prod_span_two, not_isUSInjective_zmod_two_prod_span_two⟩

/-- Existential maximal-ideal witness over `ℤ` separating `IsUPPseudoInjective` from
`Module.IsUSInjective` on `ZMod 2 × ZMod 2`. -/
theorem exists_isMaximal_isUPPseudoInjective_zmod_two_prod :
    ∃ (𝔪 : Ideal ℤ) (_ : 𝔪.IsMaximal),
      (0 : ℤ) ∉ 𝔪.primeCompl ∧
        Module.IsUSQuasiInjective ℤ 𝔪.primeCompl (ZMod 2) ∧
        ¬ IsUSInjective ℤ 𝔪.primeCompl (ZMod 2) ∧
        IsUPPseudoInjective ℤ 𝔪 (ZMod 2 × ZMod 2) ∧
        ¬ IsUSInjective ℤ 𝔪.primeCompl (ZMod 2 × ZMod 2) :=
  ⟨Ideal.span {(2 : ℤ)}, Ideal.isMaximal_span_two_int,
    (fun h0 ↦ h0 (Ideal.zero_mem _)), isUSQuasiInjective_zmod_two_span_two,
    not_isUSInjective_zmod_two_span_two, isUPPseudoInjective_zmod_two_prod_span_two,
    not_isUSInjective_zmod_two_prod_span_two⟩

/-! ### 2. Maximal- and Prime-Ideal Local-Global Criteria for Pseudo-Injectivity -/

section LocalGlobalPseudoInjective

variable {R : Type u} [CommRing R] {M : Type u} [AddCommGroup M] [Module R M]

/-- Proposition 2.11 (`\label{proplocal}`, lines 204--210): if an `R`-module `M` is
`u`-`𝔪`-pseudo-injective for every maximal ideal `𝔪` of `R`, then `M` is classically
pseudo-injective over `R`. -/
theorem isPseudoInjective_of_forall_isMaximal_isUPPseudoInjective
    (h : ∀ (𝔪 : Ideal R) [𝔪.IsMaximal], IsUPPseudoInjective R 𝔪 M) :
    IsPseudoInjective R M := by
  refine isPseudoInjective_iff.mpr fun K f hf ↦ ?_
  classical
  have hloc : ∀ m : {𝔪 : Ideal R // 𝔪.IsMaximal},
      ∃ s : R, s ∉ m.1 ∧ ∃ g : Module.End R M, g ∘ₗ K.subtype = s • f := fun ⟨𝔪, _⟩ ↦ by
    obtain ⟨s, hs, hext⟩ :=
      (isUSPseudoInjective_iff.mp (isUPPseudoInjective_iff.mp (h 𝔪))) K
    exact ⟨s, hs, hext f (IsUSMono.of_injective hf)⟩
  choose s hs g hg using hloc
  have h1 : (1 : R) ∈ Ideal.span (Set.range s) := by
    by_contra hnot
    obtain ⟨𝔪₀, h𝔪₀, hle⟩ := Ideal.exists_le_maximal (Ideal.span (Set.range s))
      (fun htop ↦ hnot (htop ▸ Submodule.mem_top))
    exact hs ⟨𝔪₀, h𝔪₀⟩ (hle (Ideal.subset_span ⟨⟨𝔪₀, h𝔪₀⟩, rfl⟩))
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp h1
  refine ⟨c.sum fun i r ↦ r • g i, LinearMap.ext fun k ↦ ?_⟩
  have hgk : ∀ i, g i (K.subtype k) = s i • f k := fun i ↦ LinearMap.congr_fun (hg i) k
  calc
    (c.sum fun i r ↦ r • g i) (K.subtype k)
        = c.sum fun i r ↦ r • g i (K.subtype k) := by
          simp [Finsupp.sum, LinearMap.coe_sum, Finset.sum_apply]
    _ = c.sum fun i r ↦ (r * s i) • f k :=
          Finsupp.sum_congr fun i _ ↦ by rw [hgk i, mul_smul]
    _ = (c.sum fun i r ↦ r • s i) • f k := by
          simp [Finsupp.sum, Finset.sum_smul, smul_eq_mul]
    _ = f k := by rw [hc, one_smul]

/-- Prime-ideal form of Proposition 2.11 (`\label{proplocal}`, lines 204--210): if an `R`-module
`M` is `u`-`𝔭`-pseudo-injective for every prime ideal `𝔭` of `R`, then `M` is classically
pseudo-injective over `R`. -/
theorem isPseudoInjective_of_forall_isPrime_isUPPseudoInjective
    (h : ∀ (𝔭 : Ideal R) [𝔭.IsPrime], IsUPPseudoInjective R 𝔭 M) :
    IsPseudoInjective R M :=
  isPseudoInjective_of_forall_isMaximal_isUPPseudoInjective fun 𝔪 _ ↦ h 𝔪

/-- On a binary self-product `M × M`, classical pseudo-injectivity is equivalent to
`u`-`𝔪`-pseudo-injectivity at every maximal ideal `𝔪` of `R`. -/
theorem isPseudoInjective_prod_iff_forall_isMaximal_isUPPseudoInjective :
    IsPseudoInjective R (M × M) ↔
      ∀ (𝔪 : Ideal R) [𝔪.IsMaximal], IsUPPseudoInjective R 𝔪 (M × M) :=
  ⟨fun h _ _ ↦ isUPPseudoInjective_iff.mpr (isUSPseudoInjective_prod_of_isPseudoInjective_prod h),
    isPseudoInjective_of_forall_isMaximal_isUPPseudoInjective⟩

/-- Proposition 2.12 (lines 214--228): if every pseudo-injective `R`-module in universe `u` is
quasi-injective, then `M` is classically pseudo-injective if and only if `M` is
`u`-`𝔭`-pseudo-injective for every prime ideal `𝔭` of `R`. -/
theorem isPseudoInjective_iff_forall_isPrime_isUPPseudoInjective_of_forall
    (hR : ∀ (N : Type u) [AddCommGroup N] [Module R N],
      IsPseudoInjective R N → IsQuasiInjective R N) :
    IsPseudoInjective R M ↔ ∀ (𝔭 : Ideal R) [𝔭.IsPrime], IsUPPseudoInjective R 𝔭 M :=
  ⟨fun hM 𝔭 _ ↦ by
    have : IsQuasiInjective R M := hR M hM
    have : Module.IsUSQuasiInjective R 𝔭.primeCompl M :=
      Module.IsQuasiInjective.isUSQuasiInjective
    exact isUPPseudoInjective_iff.mpr inferInstance,
    isPseudoInjective_of_forall_isPrime_isUPPseudoInjective⟩

/-- Proposition 2.12 (lines 214--228): if every pseudo-injective `R`-module in universe `u` is
quasi-injective, then `M` is classically pseudo-injective if and only if `M` is
`u`-`𝔪`-pseudo-injective for every maximal ideal `𝔪` of `R`. -/
theorem isPseudoInjective_iff_forall_isMaximal_isUPPseudoInjective_of_forall
    (hR : ∀ (N : Type u) [AddCommGroup N] [Module R N],
      IsPseudoInjective R N → IsQuasiInjective R N) :
    IsPseudoInjective R M ↔ ∀ (𝔪 : Ideal R) [𝔪.IsMaximal], IsUPPseudoInjective R 𝔪 M :=
  ⟨fun hM 𝔪 _ ↦
    (isPseudoInjective_iff_forall_isPrime_isUPPseudoInjective_of_forall hR).mp hM 𝔪,
    isPseudoInjective_of_forall_isMaximal_isUPPseudoInjective⟩

/-- Three-way local-global characterization of classical pseudo-injectivity (Proposition 2.12,
lines 214--228): when every pseudo-injective `R`-module in universe `u` is quasi-injective,
classical pseudo-injectivity, prime-ideal `u`-`𝔭`-pseudo-injectivity, and maximal-ideal
`u`-`𝔪`-pseudo-injectivity are equivalent for `M`. -/
theorem isPseudoInjective_local_tfae_of_forall_isPseudoInjective_isQuasiInjective
    (hR : ∀ (N : Type u) [AddCommGroup N] [Module R N],
      IsPseudoInjective R N → IsQuasiInjective R N) :
    List.TFAE
      [IsPseudoInjective R M,
        ∀ (𝔭 : Ideal R) [𝔭.IsPrime], IsUPPseudoInjective R 𝔭 M,
        ∀ (𝔪 : Ideal R) [𝔪.IsMaximal], IsUPPseudoInjective R 𝔪 M] := by
  tfae_have 1 ↔ 2 := isPseudoInjective_iff_forall_isPrime_isUPPseudoInjective_of_forall hR
  tfae_have 1 ↔ 3 := isPseudoInjective_iff_forall_isMaximal_isUPPseudoInjective_of_forall hR
  tfae_finish

end LocalGlobalPseudoInjective

/-- Non-vacuity witness for Proposition 2.12: over any commutative semisimple ring `R`, every
pseudo-injective `R`-module is quasi-injective. -/
theorem forall_isPseudoInjective_isQuasiInjective_of_isSemisimpleRing
    {R : Type u} [CommRing R] [IsSemisimpleRing R] :
    ∀ (N : Type u) [AddCommGroup N] [Module R N],
      IsPseudoInjective R N → IsQuasiInjective R N := fun N _ _ _ ↦
  ⟨fun K ↦ (LinearMap.isRelInjective_iff K.subtype N).mpr fun f ↦
    IsSemisimpleModule.extension_property K.subtype K.injective_subtype f⟩

/-- Concrete non-vacuity witness for Proposition 2.12: over `ℚ`, every pseudo-injective
`ℚ`-module is quasi-injective. -/
theorem forall_isPseudoInjective_isQuasiInjective_rat :
    ∀ (N : Type) [AddCommGroup N] [Module ℚ N],
      IsPseudoInjective ℚ N → IsQuasiInjective ℚ N :=
  forall_isPseudoInjective_isQuasiInjective_of_isSemisimpleRing (R := ℚ)

/-! ### 3. Boolean-Ring Counterexample to the Single-Module Converse and Question 3.10 -/

section CounterexampleConverse

/-- Subring of `ℕ → ZMod 2` consisting of sequences eventually constant on consecutive pairs
`(2 * n, 2 * n + 1)`. -/
private def pairEventuallyEqSubring : Subring (ℕ → ZMod 2) where
  carrier := {r : ℕ → ZMod 2 | ∃ N : ℕ, ∀ n ≥ N, r (2 * n) = r (2 * n + 1)}
  mul_mem' := by
    rintro a b ⟨Na, hNa⟩ ⟨Nb, hNb⟩
    refine ⟨max Na Nb, fun n hn ↦ ?_⟩
    change a (2 * n) * b (2 * n) = a (2 * n + 1) * b (2 * n + 1)
    rw [hNa n (le_of_max_le_left hn), hNb n (le_of_max_le_right hn)]
  one_mem' := ⟨0, fun _ _ ↦ rfl⟩
  add_mem' := by
    rintro a b ⟨Na, hNa⟩ ⟨Nb, hNb⟩
    refine ⟨max Na Nb, fun n hn ↦ ?_⟩
    change a (2 * n) + b (2 * n) = a (2 * n + 1) + b (2 * n + 1)
    rw [hNa n (le_of_max_le_left hn), hNb n (le_of_max_le_right hn)]
  zero_mem' := ⟨0, fun _ _ ↦ rfl⟩
  neg_mem' := by
    rintro a ⟨Na, hNa⟩
    refine ⟨Na, fun n hn ↦ ?_⟩
    change -a (2 * n) = -a (2 * n + 1)
    rw [hNa n hn]

private lemma zmod_two_mul_self (z : ZMod 2) : z * z = z := by
  fin_cases z <;> rfl

private lemma zmod_two_eq_one_of_ne_zero {z : ZMod 2} (hz : z ≠ 0) : z = 1 := by
  fin_cases z
  · exact (hz rfl).elim
  · rfl

private lemma zmod_two_eq_zero_of_ne_one {z : ZMod 2} (hz : z ≠ 1) : z = 0 := by
  fin_cases z
  · rfl
  · exact (hz rfl).elim

private lemma isPseudoInjective_self_of_idempotent {A : Type*} [CommRing A]
    (hidem : ∀ a : A, a * a = a) : IsPseudoInjective A A := by
  refine isPseudoInjective_iff.mpr fun K f hf ↦ ⟨LinearMap.id, LinearMap.ext fun x ↦ ?_⟩
  have hfx_mul : f x = (x : A) * f x := by
    have hxx : (x : A) • x = x := Subtype.ext (hidem x.1)
    calc
      f x = f ((x : A) • x) := by rw [hxx]
      _ = (x : A) * f x := f.map_smul x.1 x
  have hy_zero : (1 - f x) • x = 0 := by
    apply hf
    rw [f.map_smul, map_zero, smul_eq_mul, sub_mul, one_mul, hidem (f x), sub_self]
  have hx_eq : (1 - f x) * (x : A) = 0 := congrArg Subtype.val hy_zero
  rw [sub_mul, one_mul, sub_eq_zero] at hx_eq
  change (x : A) = f x
  rw [hx_eq, mul_comm, ← hfx_mul]

/-- Ideal of eventually-zero sequences inside `pairEventuallyEqSubring`. -/
private def eventuallyZeroIdeal : Ideal pairEventuallyEqSubring where
  carrier := {r : pairEventuallyEqSubring | ∃ N : ℕ, ∀ k ≥ N, r.1 k = 0}
  add_mem' := by
    rintro a b ⟨Na, hNa⟩ ⟨Nb, hNb⟩
    refine ⟨max Na Nb, fun k hk ↦ ?_⟩
    change a.1 k + b.1 k = 0
    rw [hNa k (le_of_max_le_left hk), hNb k (le_of_max_le_right hk), add_zero]
  zero_mem' := ⟨0, fun _ _ ↦ rfl⟩
  smul_mem' := by
    rintro c x ⟨Nx, hNx⟩
    refine ⟨Nx, fun k hk ↦ ?_⟩
    change c.1 k * x.1 k = 0
    rw [hNx k hk, mul_zero]

private noncomputable def enumUnbounded {P : ℕ → Prop} (hP : ∀ M : ℕ, ∃ n ≥ M, P n) : ℕ → ℕ
  | 0 => Classical.choose (hP 0)
  | m + 1 => Classical.choose (hP (enumUnbounded hP m + 1))

private lemma enumUnbounded_spec {P : ℕ → Prop} (hP : ∀ M : ℕ, ∃ n ≥ M, P n) (m : ℕ) :
    P (enumUnbounded hP m) := by
  cases m with
  | zero => exact (Classical.choose_spec (hP 0)).2
  | succ m => exact (Classical.choose_spec (hP (enumUnbounded hP m + 1))).2

private lemma enumUnbounded_strictMono {P : ℕ → Prop} (hP : ∀ M : ℕ, ∃ n ≥ M, P n) :
    StrictMono (enumUnbounded hP) :=
  strictMono_nat_of_lt_succ fun m ↦ (Classical.choose_spec (hP (enumUnbounded hP m + 1))).1

private lemma refute_pair_extension {𝔪 : Ideal pairEventuallyEqSubring} [𝔪.IsMaximal]
    {s t : pairEventuallyEqSubring} (C : Set ℕ)
    (hext : ∀ f : eventuallyZeroIdeal →ₗ[pairEventuallyEqSubring] pairEventuallyEqSubring,
      f.IsUSMono 𝔪.primeCompl →
        ∃ g : Module.End pairEventuallyEqSubring pairEventuallyEqSubring,
          g ∘ₗ eventuallyZeroIdeal.subtype = s • f)
    (ht : t ∉ 𝔪) (hC_unb : ∀ N : ℕ, ∃ n ≥ N, n ∈ C)
    (hC_s : ∀ n ∈ C, s.1 (2 * n) = 1 ∧ s.1 (2 * n + 1) = 1)
    (hC_disj : ∀ k : ℕ, t.1 k = 1 → k / 2 ∉ C) : False := by
  classical
  let R := pairEventuallyEqSubring
  let c : ℕ → ZMod 2 := fun k ↦ if k % 2 = 1 ∧ k / 2 ∈ C then 0 else 1
  let f : eventuallyZeroIdeal →ₗ[R] R :=
    { toFun := fun x ↦ ⟨fun k ↦ c k * x.1.1 k, by
        obtain ⟨Nx, hNx⟩ := x.2
        refine ⟨Nx, fun n hn ↦ ?_⟩
        have h1 : 2 * n ≥ Nx := by omega
        have h2 : 2 * n + 1 ≥ Nx := by omega
        simp [hNx (2 * n) h1, hNx (2 * n + 1) h2]⟩
      map_add' := fun x y ↦ by ext k; exact mul_add (c k) (x.1.1 k) (y.1.1 k)
      map_smul' := fun r x ↦ by ext k; exact mul_left_comm (c k) (r.1 k) (x.1.1 k) }
  have hf_mono : f.IsUSMono 𝔪.primeCompl := by
    refine isUSMono_iff.mpr ⟨t, ht, fun x hx ↦ ?_⟩
    ext k
    change t.1 k * x.1.1 k = 0
    rcases eq_or_ne (t.1 k) 0 with ht0 | ht1
    · rw [ht0, zero_mul]
    · have htv : t.1 k = 1 := zmod_two_eq_one_of_ne_zero ht1
      have hnotC : k / 2 ∉ C := hC_disj k htv
      have hck : c k = 1 := ite_eq_right_iff.mpr fun h ↦ (hnotC h.2).elim
      have hfxk : c k * x.1.1 k = 0 := congrFun (congrArg Subtype.val hx) k
      rw [hck, one_mul] at hfxk
      rw [hfxk, mul_zero]
  obtain ⟨g, hg⟩ := hext f hf_mono
  obtain ⟨Nu, hNu⟩ := (g 1).2
  obtain ⟨n, hn_ge, hnC⟩ := hC_unb Nu
  let singleElem : ℕ → eventuallyZeroIdeal := fun j ↦
    ⟨⟨fun k ↦ if k = j then (1 : ZMod 2) else 0, j + 1, fun m hm ↦ by
      have h1 : 2 * m ≠ j := by omega
      have h2 : 2 * m + 1 ≠ j := by omega
      simp [h1, h2]⟩,
      j + 1, fun m hm ↦ ite_eq_right_iff.mpr fun hmj ↦ by omega⟩
  have eval_at : ∀ j : ℕ, (g 1).1 j = s.1 j * c j := fun j ↦ by
    have hj := congrFun (congrArg Subtype.val (LinearMap.congr_fun hg (singleElem j))) j
    have hmul : ((singleElem j : R) • (1 : R)) = (singleElem j : R) := mul_one _
    have h1j : (singleElem j : R).1 j = 1 := by simp [singleElem]
    have hgj : (g (singleElem j : R)).1 j = (g 1).1 j := by
      rw [← hmul, g.map_smul]
      change (singleElem j : R).1 j * (g 1).1 j = (g 1).1 j
      rw [h1j, one_mul]
    simpa [f, singleElem] using hgj.symm.trans hj
  have h_even : (g 1).1 (2 * n) = 1 := by
    rw [eval_at (2 * n), (hC_s n hnC).1]
    have hc0 : c (2 * n) = 1 := ite_eq_right_iff.mpr fun h ↦ by omega
    rw [hc0, mul_one]
  have h_odd : (g 1).1 (2 * n + 1) = 0 := by
    rw [eval_at (2 * n + 1), (hC_s n hnC).2]
    have hcond : (2 * n + 1) % 2 = 1 ∧ (2 * n + 1) / 2 ∈ C :=
      ⟨by omega, by rwa [show (2 * n + 1) / 2 = n by omega]⟩
    have hc1 : c (2 * n + 1) = 0 := ite_eq_left_iff.mpr fun hnot ↦ (hnot hcond).elim
    rw [hc1, mul_zero]
  have heq := hNu n hn_ge
  rw [h_even, h_odd] at heq
  exact absurd heq (by decide : (1 : ZMod 2) ≠ 0)

/-- There exists a commutative Boolean ring `R`, a maximal ideal `𝔪` of `R`, and an `R`-module `M`
such that `M` is classically pseudo-injective over `R` but not `u`-`𝔪`-pseudo-injective, showing
that the single-module converse of `isPseudoInjective_of_forall_isMaximal_isUPPseudoInjective`
(Proposition 2.11) fails and answering Question 3.10 (`v3`, lines 402--404)
in the negative. -/
theorem exists_isPseudoInjective_and_not_isUPPseudoInjective :
    ∃ (R : Type) (_ : CommRing R) (M : Type) (_ : AddCommGroup M) (_ : Module R M)
      (𝔪 : Ideal R) (_ : 𝔪.IsMaximal),
      IsPseudoInjective R M ∧ ¬ IsUPPseudoInjective R 𝔪 M := by
  classical
  let R := pairEventuallyEqSubring
  have hpi : IsPseudoInjective R R :=
    isPseudoInjective_self_of_idempotent fun a ↦ Subtype.ext (funext fun k ↦ zmod_two_mul_self _)
  have hne_top : eventuallyZeroIdeal ≠ ⊤ := fun htop ↦ by
    obtain ⟨N, hN⟩ : (1 : R) ∈ eventuallyZeroIdeal := htop ▸ Submodule.mem_top
    exact absurd (hN N (le_refl N)) (by decide : (1 : ZMod 2) ≠ 0)
  obtain ⟨𝔪, h𝔪, hle⟩ := Ideal.exists_le_maximal eventuallyZeroIdeal hne_top
  refine ⟨R, inferInstance, R, inferInstance, inferInstance, 𝔪, h𝔪, hpi, fun hup ↦ ?_⟩
  obtain ⟨s, hs, hext⟩ :=
    (isUSPseudoInjective_iff.mp (isUPPseudoInjective_iff.mp hup)) eventuallyZeroIdeal
  obtain ⟨Ns, hNs⟩ := s.2
  have hP : ∀ M : ℕ, ∃ n ≥ M, s.1 (2 * n) = 1 ∧ s.1 (2 * n + 1) = 1 := by
    intro M
    by_contra hno
    push Not at hno
    have hsK : s ∈ eventuallyZeroIdeal := by
      refine ⟨2 * max M Ns, fun k hk ↦ ?_⟩
      have hdiv : max M Ns ≤ k / 2 := by omega
      have hpair := hNs (k / 2) (le_of_max_le_right hdiv)
      have hnot := hno (k / 2) (le_of_max_le_left hdiv)
      have h0 : s.1 (2 * (k / 2)) = 0 := by
        rcases eq_or_ne (s.1 (2 * (k / 2))) 0 with h0 | h1
        · exact h0
        · have hv : s.1 (2 * (k / 2)) = 1 := zmod_two_eq_one_of_ne_zero h1
          exact absurd (hpair ▸ hv) (hnot hv)
      rcases Nat.mod_two_eq_zero_or_one k with hmod | hmod
      · conv_lhs => rw [show k = 2 * (k / 2) by omega]
        exact h0
      · conv_lhs => rw [show k = 2 * (k / 2) + 1 by omega]
        rw [← hpair]
        exact h0
    exact hs (hle hsK)
  let seq := enumUnbounded hP
  have hseq_mono : StrictMono seq := enumUnbounded_strictMono hP
  let B₂ : Set ℕ := Set.range fun m : ℕ ↦ seq (2 * m + 1)
  let B₁ : Set ℕ := {n : ℕ | s.1 (2 * n) = 1 ∧ s.1 (2 * n + 1) = 1} \ B₂
  let mkPairElem : Set ℕ → R := fun B ↦
    ⟨fun k ↦ if k / 2 ∈ B then 1 else 0, 0, fun n _ ↦ by
      have h1 : (2 * n) / 2 = n := by omega
      have h2 : (2 * n + 1) / 2 = n := by omega
      simp [h1, h2]⟩
  let t₁ : R := mkPairElem B₁
  let t₂ : R := mkPairElem B₂
  have hdiff_mem : s - (t₁ + t₂) ∈ eventuallyZeroIdeal := by
    refine ⟨2 * Ns, fun k hk ↦ ?_⟩
    have hn : Ns ≤ k / 2 := by omega
    have hpair := hNs (k / 2) hn
    have hval : s.1 k = s.1 (2 * (k / 2)) := by
      rcases Nat.mod_two_eq_zero_or_one k with hmod | hmod
      · conv_lhs => rw [show k = 2 * (k / 2) by omega]
      · conv_lhs => rw [show k = 2 * (k / 2) + 1 by omega]
        rw [← hpair]
    change s.1 k - (t₁.1 k + t₂.1 k) = 0
    by_cases hb₂ : k / 2 ∈ B₂
    · rcases hb₂ with ⟨m, hm⟩
      change seq (2 * m + 1) = k / 2 at hm
      have hspec : s.1 (2 * seq (2 * m + 1)) = 1 ∧ s.1 (2 * seq (2 * m + 1) + 1) = 1 :=
        enumUnbounded_spec hP (2 * m + 1)
      rw [hm] at hspec
      have hb₂' : k / 2 ∈ B₂ := ⟨m, hm⟩
      have hb₁ : k / 2 ∉ B₁ := fun h ↦ h.2 hb₂'
      simp [t₁, t₂, mkPairElem, hb₁, hb₂', hval, hspec.1]
    · by_cases hs1 : s.1 (2 * (k / 2)) = 1
      · have hb₁ : k / 2 ∈ B₁ := ⟨⟨hs1, hpair ▸ hs1⟩, hb₂⟩
        simp [t₁, t₂, mkPairElem, hb₁, hb₂, hval, hs1]
      · have hs0 : s.1 (2 * (k / 2)) = 0 := zmod_two_eq_zero_of_ne_one hs1
        have hb₁ : k / 2 ∉ B₁ := fun h ↦ hs1 h.1.1
        simp [t₁, t₂, mkPairElem, hb₁, hb₂, hval, hs0]
  have ht_or : t₁ ∉ 𝔪 ∨ t₂ ∉ 𝔪 := by
    by_contra hboth
    push Not at hboth
    have hsum : t₁ + t₂ ∈ 𝔪 := 𝔪.add_mem hboth.1 hboth.2
    have hs_mem : s ∈ 𝔪 := by
      simpa using 𝔪.add_mem (hle hdiff_mem) hsum
    exact hs hs_mem
  rcases ht_or with ht₁ | ht₂
  · refine refute_pair_extension B₂ hext ht₁ (fun N ↦ ⟨seq (2 * N + 1), ?_, N, rfl⟩) ?_ ?_
    · exact le_trans (by omega : N ≤ 2 * N + 1) (hseq_mono.id_le (2 * N + 1))
    · rintro _ ⟨m, rfl⟩; exact enumUnbounded_spec hP (2 * m + 1)
    · intro k hk hmem
      have hkB₁ : k / 2 ∈ B₁ := by
        by_contra hnot
        simp [t₁, mkPairElem, hnot] at hk
      exact hkB₁.2 hmem
  · refine refute_pair_extension B₁ hext ht₂ (fun N ↦ ⟨seq (2 * N), ?_, ?_⟩) (fun _ h ↦ h.1) ?_
    · exact le_trans (by omega : N ≤ 2 * N) (hseq_mono.id_le (2 * N))
    · refine ⟨enumUnbounded_spec hP (2 * N), ?_⟩
      rintro ⟨m, hm⟩
      have hidx := hseq_mono.injective hm
      omega
    · intro k hk hmem
      have hkB₂ : k / 2 ∈ B₂ := by
        by_contra hnot
        simp [t₂, mkPairElem, hnot] at hk
      exact hmem.2 hkB₂

/-- Question 3.10 negative witness (`v3`, lines 402--404): there exists a nontrivial commutative
ring `R`, a maximal ideal `𝔪` of `R`, and a pseudo-injective `R`-module `M` that is neither
quasi-injective nor `u`-`𝔪`-pseudo-injective. -/
theorem exists_isPseudoInjective_not_isQuasiInjective_and_not_isUPPseudoInjective :
    ∃ (R : Type) (_ : CommRing R) (_ : Nontrivial R)
      (M : Type) (_ : AddCommGroup M) (_ : Module R M)
      (𝔪 : Ideal R) (_ : 𝔪.IsMaximal),
      IsPseudoInjective R M ∧ ¬ IsQuasiInjective R M ∧ ¬ IsUPPseudoInjective R 𝔪 M := by
  obtain ⟨R, hR, M, hMadd, hMmod, 𝔪, h𝔪, hpi, hnot⟩ :=
    exists_isPseudoInjective_and_not_isUPPseudoInjective
  have hprime : 𝔪.IsPrime := h𝔪.isPrime
  have hnt : Nontrivial R :=
    nontrivial_of_ne (1 : R) 0 fun h1 ↦
      absurd 𝔪.zero_mem (by rw [← h1]; exact hprime.one_notMem)
  refine ⟨R, hR, hnt, M, hMadd, hMmod, 𝔪, h𝔪, hpi, fun hqi ↦ ?_, hnot⟩
  have : IsQuasiInjective R M := hqi
  have : Module.IsUSQuasiInjective R 𝔪.primeCompl M :=
    Module.IsQuasiInjective.isUSQuasiInjective
  exact hnot (isUPPseudoInjective_iff.mpr inferInstance)

end CounterexampleConverse

end Papers.arxiv_2509_05843
