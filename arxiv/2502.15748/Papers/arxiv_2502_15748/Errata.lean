module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reza Ameri, Behnam Afshar, "Zariski
   topology of (Krasner) hyperrings", arXiv:2502.15748 (v1), https://arxiv.org/abs/2502.15748.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_15748.LocalizationQuotients
public import Papers.arxiv_2502_15748.Functoriality

/-!
# Counterexamples and Amended Statements (`arXiv:2502.15748v1`)

This module formalizes machine-checked counterexamples on canonical commutative Krasner hyperring
carriers together with amended formulations for statements in Reza Ameri and Behnam Afshar,
*Zariski topology of (Krasner) hyperrings* (`arXiv:2502.15748v1`):

1. **Remark 3.5 (`main.tex` line 371)**: `V(S_i ∩ S_j) = V(S_i) ∪ V(S_j)` fails for arbitrary
   subsets `S_i, S_j ⊆ R` (counterexample on `R = DiscreteHyper ℤ` with `S₁ = {⟨2⟩}`,
   `S₂ = {⟨3⟩}`); it holds as an inclusion `V(S₁) ∪ V(S₂) ⊆ V(S₁ ∩ S₂)` for arbitrary subsets
   and as an equality `V(I ⊓ J) = V(I) ∪ V(J)` for two-sided hyperideals `I, J`.
2. **Corollary 3.13 (`main.tex` lines 500–505) & Theorem 3.15 (`main.tex` lines 526–537)**:
   Nontrivial idempotents or disconnectedness of `Spec(R)` do not imply an algebraic product
   decomposition `R ≃ KrasnerProd R₁ R₂` in general (counterexample on the 5-element Krasner
   quotient hyperring `(ℤ/3ℤ × ℤ/3ℤ) / {±1}`); rather, they yield a topological splitting
   `Spec(R ⧸ I) ⊕ Spec(R ⧸ J) ≃ₜ Spec(R)` along comaximal proper hyperideals `I, J`, and
   recover an algebraic product decomposition `A ≃+* (A ⧸ I₀) × (A ⧸ J₀)` when `R = DiscreteHyper A`
   is a classical commutative ring.
3. **Proposition 3.30 (`main.tex` lines 693–699)**: `Spec(S⁻¹R)` irreducible does not imply
   `Spec(R)` is irreducible (counterexample on
   `R = KrasnerProd (DiscreteHyper (ZMod 2)) (DiscreteHyper (ZMod 3))` localized at
   `S = Submonoid.powers ⟨⟨1⟩, ⟨0⟩⟩`); the forward implication gives `nil(R) ∩ S = ∅`, and the
   equivalence holds when `S` consists of non-zero-divisors modulo `nil(R)`.
4. **Proposition 3.31 (`main.tex` lines 705–710)**: Both directions of
   "`Spec(S⁻¹R)` is disconnected iff `Spec(R)` is disconnected" fail in general:
   - `(←)` fails on `R = KrasnerProd (DiscreteHyper (ZMod 2)) (DiscreteHyper (ZMod 3))` at
     `S = Submonoid.powers ⟨⟨1⟩, ⟨0⟩⟩` (`Spec(R)` is disconnected while `Spec(S⁻¹R)` is a
     singleton, hence connected);
   - `(→)` fails on `R = DiscreteHyper {(a, b) ∈ ℤ × ℤ | 2 ∣ b - a}` localized at
     `S = Submonoid.powers ⟨(2, 2)⟩` (`Spec(R)` is connected while `Spec(S⁻¹R)` splits along
     the nontrivial idempotent `(0, 2) / (2, 2)`).
5. **Theorem 4.13(ii) (`main.tex` lines 1056–1070)**: The canonical quotient map `P ↦ P / γ*`
   is not well-defined on all of `Spec(R)` because non-normal prime hyperideals `P` (with
   `γ*(0) ≰ P`) map to the unit hyperideal `⊤` in `R / γ*` (witnessed on `Ex8` at
   `ex8MaxNonNormal`); restricting the domain to `V(γ*(0))` yields the natural homeomorphism
   `Spec(DiscreteHyper (R / γ*)) ≃ₜ V(γ*(0))`.
-/

@[expose] public section

namespace Papers.arxiv_2502_15748

private lemma sum_not_connectedSpace {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (hX : Nonempty X) (hY : Nonempty Y) : ¬ ConnectedSpace (X ⊕ Y) := by
  intro hconn
  have hclopen : IsClopen (Set.range (Sum.inl : X → X ⊕ Y)) :=
    ⟨isClosed_range_inl, isOpen_range_inl⟩
  rcases (@isClopen_iff (X ⊕ Y) _ hconn.toPreconnectedSpace (Set.range Sum.inl)).mp hclopen with
    hemp | huniv
  · obtain ⟨x⟩ := hX
    have hx : Sum.inl x ∈ (∅ : Set (X ⊕ Y)) := hemp ▸ Set.mem_range_self x
    exact hx
  · obtain ⟨y⟩ := hY
    have hy : Sum.inr y ∈ Set.range (Sum.inl : X → X ⊕ Y) := huniv ▸ trivial
    rcases hy with ⟨x, hxy⟩
    exact Sum.inl_ne_inr hxy

section Erratum1Remark3_6

/-- **Counterexample (Remark 3.5, line 371 of `main.tex`)**:
On the nontrivial commutative Krasner hyperring `R = DiscreteHyper ℤ` and subsets
`S₁ = {⟨2⟩}`, `S₂ = {⟨3⟩}`, we have `S₁ ∩ S₂ = ∅`, so `V(S₁ ∩ S₂) = Set.univ`, whereas
`V(S₁) ∪ V(S₂)` excludes the zero prime hyperideal `⊥`. -/
theorem erratum1_remark3_6_counterexample :
    ∃ (R : Type) (_ : CommKrasnerHyperring R) (_ : Nontrivial R) (S₁ S₂ : Set R),
      def3_3_V (S₁ ∩ S₂) ≠ def3_3_V S₁ ∪ def3_3_V S₂ := by
  refine ⟨DiscreteHyper ℤ, inferInstance, inferInstance,
    {(⟨2⟩ : DiscreteHyper ℤ)}, {(⟨3⟩ : DiscreteHyper ℤ)}, fun heq ↦ ?_⟩
  have hdisj : ({(⟨2⟩ : DiscreteHyper ℤ)} : Set (DiscreteHyper ℤ)) ∩ {⟨3⟩} = ∅ := by
    ext ⟨n⟩
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff, DiscreteHyper.ext_iff,
      Set.mem_empty_iff_false, iff_false, not_and]
    intro h2 h3
    omega
  let P₀ : Spec (DiscreteHyper ℤ) :=
    (DiscreteHyper.krasnerSpectrumOrderIso ℤ).symm ⟨⊥, Ideal.isPrime_bot⟩
  have hmem_lhs : P₀ ∈ def3_3_V
      (({(⟨2⟩ : DiscreteHyper ℤ)} : Set (DiscreteHyper ℤ)) ∩ {⟨3⟩}) := by
    rw [hdisj]
    exact Set.empty_subset _
  rw [heq] at hmem_lhs
  rcases hmem_lhs with h2 | h3
  · have h2' : (⟨2⟩ : DiscreteHyper ℤ) ∈ P₀.asHyperideal := h2 (Set.mem_singleton _)
    change (2 : ℤ) ∈ (⊥ : Ideal ℤ) at h2'
    rw [Ideal.mem_bot] at h2'
    norm_num at h2'
  · have h3' : (⟨3⟩ : DiscreteHyper ℤ) ∈ P₀.asHyperideal := h3 (Set.mem_singleton _)
    change (3 : ℤ) ∈ (⊥ : Ideal ℤ) at h3'
    rw [Ideal.mem_bot] at h3'
    norm_num at h3'

/-- **Amended Formulation (Remark 3.5)**: For arbitrary subsets `S₁, S₂ ⊆ R`, one has the inclusion
`V(S₁) ∪ V(S₂) ⊆ V(S₁ ∩ S₂)`, and equality `V(I ⊓ J) = V(I) ∪ V(J)` holds when `I, J` are
two-sided hyperideals. -/
theorem erratum1_remark3_6_repair {R : Type*} [CommKrasnerHyperring R]
    (S₁ S₂ : Set R) (I J : Hyperideal R) :
    (def3_3_V S₁ ∪ def3_3_V S₂ ⊆ def3_3_V (S₁ ∩ S₂)) ∧
      (def3_3_V ((I ⊓ J : Hyperideal R) : Set R) = def3_3_V (I : Set R) ∪ def3_3_V (J : Set R)) :=
  ⟨Set.union_subset (KrasnerSpectrum.zeroLocus_anti Set.inter_subset_left)
      (KrasnerSpectrum.zeroLocus_anti Set.inter_subset_right),
    KrasnerSpectrum.zeroLocus_inf I J⟩

end Erratum1Remark3_6

section ErratumCor3_14AndThm3_16

private def signSubgroup : Subgroup (ZMod 3 × ZMod 3)ˣ where
  carrier := {1, -1}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb ⊢
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp
  one_mem' := Set.mem_insert _ _
  inv_mem' {a} ha := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha ⊢
    rcases ha with rfl | rfl <;> simp

private abbrev Quot5 : Type := KrasnerQuotient signSubgroup

private def quot5ToFin5Raw (p : ZMod 3 × ZMod 3) : Fin 5 :=
  if p = (0, 0) then 0
  else if p = (1, 1) ∨ p = (2, 2) then 1
  else if p = (1, 2) ∨ p = (2, 1) then 2
  else if p = (1, 0) ∨ p = (2, 0) then 3
  else 4

private def quot5OfFin5Raw (k : Fin 5) : ZMod 3 × ZMod 3 :=
  match k with
  | 0 => (0, 0)
  | 1 => (1, 1)
  | 2 => (1, 2)
  | 3 => (1, 0)
  | 4 => (0, 1)

private lemma quot5ToFin5Raw_eq {p q : ZMod 3 × ZMod 3} (h : krasnerOrbitRel signSubgroup p q) :
    quot5ToFin5Raw p = quot5ToFin5Raw q := by
  rcases h with ⟨u, hu, rfl⟩
  simp only [signSubgroup, Subgroup.mem_mk, Submonoid.mem_mk, Subsemigroup.mem_mk,
    Set.mem_insert_iff, Set.mem_singleton_iff] at hu
  rcases hu with rfl | rfl
  · simp
  · revert p; decide

private def quot5EquivFin5 : Quot5 ≃ Fin 5 where
  toFun := Quotient.lift quot5ToFin5Raw (fun _ _ h ↦ quot5ToFin5Raw_eq h)
  invFun k := KrasnerQuotient.mk signSubgroup (quot5OfFin5Raw k)
  left_inv q := by
    refine KrasnerQuotient.ind (fun p ↦ ?_) q
    change KrasnerQuotient.mk signSubgroup (quot5OfFin5Raw (quot5ToFin5Raw p)) =
      KrasnerQuotient.mk signSubgroup p
    rw [KrasnerQuotient.mk_eq_mk_iff]
    have hex : ∀ x : ZMod 3 × ZMod 3,
        ∃ u : (ZMod 3 × ZMod 3)ˣ, (u = 1 ∨ u = -1) ∧ x = quot5OfFin5Raw (quot5ToFin5Raw x) * u := by
      decide
    rcases hex p with ⟨u, hu, hpu⟩
    exact ⟨u, hu, hpu⟩
  right_inv k := by
    change quot5ToFin5Raw (quot5OfFin5Raw k) = k
    revert k; decide

private def quot5Idemp : Quot5 := KrasnerQuotient.mk signSubgroup (1, 0)

private lemma quot5Idemp_isNontrivialIdempotent : IsNontrivialIdempotent quot5Idemp := by
  refine ⟨?_, ?_, ?_⟩
  · change KrasnerQuotient.mk signSubgroup (1, 0) * KrasnerQuotient.mk signSubgroup (1, 0) =
      KrasnerQuotient.mk signSubgroup (1, 0)
    rw [KrasnerQuotient.mk_mul]
    congr 1
  · intro h0
    have h0' : (quot5EquivFin5 quot5Idemp : Fin 5) = quot5EquivFin5 0 :=
      congrArg quot5EquivFin5 h0
    have hneq : (quot5EquivFin5 quot5Idemp : Fin 5) ≠ quot5EquivFin5 0 := by decide
    exact hneq h0'
  · intro h1
    have h1' : (quot5EquivFin5 quot5Idemp : Fin 5) = quot5EquivFin5 1 :=
      congrArg quot5EquivFin5 h1
    have hneq : (quot5EquivFin5 quot5Idemp : Fin 5) ≠ quot5EquivFin5 1 := by decide
    exact hneq h1'

private lemma quot5_not_connected : ¬ ConnectedSpace (Spec Quot5) := by
  obtain ⟨I, J, _, _, hItop, hJtop, ⟨heqv⟩⟩ :=
    (cor3_14_idempotent_product_and_spectrum_splitting).2
      ⟨quot5Idemp, quot5Idemp_isNontrivialIdempotent⟩
  obtain ⟨MI, hMI, hIMI⟩ := Hyperideal.exists_le_isMaximal hItop
  obtain ⟨MJ, hMJ, hJMJ⟩ := Hyperideal.exists_le_isMaximal hJtop
  have hneI : Nonempty (Spec (Quot5 ⧸ I)) :=
    ⟨(KrasnerSpectrum.quotientHomeomorphZeroLocus I).symm ⟨⟨MI, hMI.isPrime⟩, hIMI⟩⟩
  have hneJ : Nonempty (Spec (Quot5 ⧸ J)) :=
    ⟨(KrasnerSpectrum.quotientHomeomorphZeroLocus J).symm ⟨⟨MJ, hMJ.isPrime⟩, hJMJ⟩⟩
  intro hconn
  exact sum_not_connectedSpace hneI hneJ (heqv.connectedSpace_iff.mpr hconn)

private lemma quot5_not_krasnerEquiv_prod {R₁ R₂ : Type*}
    [CommKrasnerHyperring R₁] [CommKrasnerHyperring R₂]
    [Nontrivial R₁] [Nontrivial R₂] :
    IsEmpty (KrasnerEquiv Quot5 (KrasnerProd R₁ R₂)) := by
  refine ⟨fun e ↦ ?_⟩
  have hfinQ : Finite Quot5 := Finite.of_equiv (Fin 5) quot5EquivFin5.symm
  have hfinP : Finite (KrasnerProd R₁ R₂) := Finite.of_equiv Quot5 e.toEquiv
  have hfin1 : Finite R₁ :=
    Finite.of_injective (fun a : R₁ ↦ (⟨a, 0⟩ : KrasnerProd R₁ R₂))
      (fun a₁ a₂ h ↦ congrArg KrasnerProd.fst h)
  have hfin2 : Finite R₂ :=
    Finite.of_injective (fun b : R₂ ↦ (⟨0, b⟩ : KrasnerProd R₁ R₂))
      (fun b₁ b₂ h ↦ congrArg KrasnerProd.snd h)
  let _ := Fintype.ofFinite Quot5
  let _ := Fintype.ofFinite R₁
  let _ := Fintype.ofFinite R₂
  have h1 : 1 < Fintype.card R₁ := Fintype.one_lt_card
  have h2 : 1 < Fintype.card R₂ := Fintype.one_lt_card
  have hprod : Fintype.card R₁ * Fintype.card R₂ = 5 := by
    rw [← Fintype.card_prod, ← Fintype.card_congr (KrasnerProd.equiv (R := R₁) (S := R₂)),
      ← Fintype.card_congr e.toEquiv, Fintype.card_congr quot5EquivFin5, Fintype.card_fin]
  have hle : Fintype.card R₁ ≤ 5 := by
    calc Fintype.card R₁ = Fintype.card R₁ * 1 := (mul_one _).symm
      _ ≤ Fintype.card R₁ * Fintype.card R₂ := Nat.mul_le_mul_left _ (by omega)
      _ = 5 := hprod
  interval_cases Fintype.card R₁ <;> omega

/-- **Counterexample (Corollary 3.13, lines 500–505, and
Theorem 3.15, lines 526–537 of `main.tex`)**: On the nontrivial 5-element commutative
Krasner quotient hyperring `R = (ℤ/3ℤ × ℤ/3ℤ) / {±1}`, `R` admits the nontrivial idempotent
`[(1, 0)]` and has disconnected Zariski spectrum `Spec(R)`, yet `R` is not isomorphic
(`KrasnerEquiv`) to `KrasnerProd R₁ R₂` for any nontrivial commutative Krasner hyperrings
`R₁, R₂` (since `|R| = 5` is prime). -/
theorem erratum_cor3_14_thm3_16_counterexample :
    ∃ (R : Type) (_ : CommKrasnerHyperring R) (_ : Nontrivial R),
      (∃ e : R, IsNontrivialIdempotent e) ∧
        ¬ ConnectedSpace (Spec R) ∧
        ∀ (R₁ R₂ : Type) [CommKrasnerHyperring R₁] [CommKrasnerHyperring R₂],
          Nontrivial R₁ → Nontrivial R₂ → IsEmpty (KrasnerEquiv R (KrasnerProd R₁ R₂)) := by
  have hnt : Nontrivial Quot5 := ⟨⟨0, 1, fun h01 ↦ by
    have h01' : (quot5EquivFin5 (0 : Quot5) : Fin 5) = quot5EquivFin5 1 :=
      congrArg quot5EquivFin5 h01
    have hneq : (quot5EquivFin5 (0 : Quot5) : Fin 5) ≠ quot5EquivFin5 1 := by decide
    exact hneq h01'⟩⟩
  refine ⟨Quot5, inferInstance, hnt, ⟨quot5Idemp, quot5Idemp_isNontrivialIdempotent⟩,
    quot5_not_connected, fun R₁ R₂ _ _ h₁ h₂ ↦ @quot5_not_krasnerEquiv_prod R₁ R₂ _ _ h₁ h₂⟩

/-- **Amended Formulation (Corollary 3.13 and Theorem 3.15)**: Nontrivial idempotents or
disconnectedness of `Spec(R)` yield a
topological decomposition `Spec(R ⧸ I) ⊕ Spec(R ⧸ J) ≃ₜ Spec(R)` along comaximal proper
hyperideals `I, J`, and when `R = DiscreteHyper A` is a classical commutative ring, `A`
decomposes as a nontrivial ring product `A ≃+* (A ⧸ I₀) × (A ⧸ J₀)`
(`cor3_14_idempotent_product_and_spectrum_splitting`, `thm3_16_disconnected_decomp`, and
`thm3_16_classical_ring_product_decomp`). -/
theorem erratum_cor3_14_thm3_16_repair {R : Type*} [CommKrasnerHyperring R] [Nontrivial R] :
    ((∃ e : R, IsNontrivialIdempotent e) →
      ∃ I J : Hyperideal R, AreComaximal I J ∧ I * J = ⊥ ∧ I ≠ ⊤ ∧ J ≠ ⊤ ∧
        Nonempty (Spec (R ⧸ I) ⊕ Spec (R ⧸ J) ≃ₜ Spec R)) ∧
    (¬ ConnectedSpace (Spec R) →
      ∃ I J : Hyperideal R, AreComaximal I J ∧ I * J ≤ Hyperideal.nilradical R ∧
        I ≠ ⊤ ∧ J ≠ ⊤ ∧ Nonempty (Spec (R ⧸ I) ⊕ Spec (R ⧸ J) ≃ₜ Spec R)) ∧
    (∀ (A : Type*) [CommRing A] [Nontrivial A],
      ¬ ConnectedSpace (Spec (DiscreteHyper A)) →
        ∃ I₀ J₀ : Ideal A, I₀ ≠ ⊤ ∧ J₀ ≠ ⊤ ∧
          Nonempty (A ≃+* (A ⧸ I₀) × (A ⧸ J₀))) :=
  ⟨(cor3_14_idempotent_product_and_spectrum_splitting).2,
    thm3_16_disconnected_decomp,
    fun _ _ _ hdisc ↦ thm3_16_classical_ring_product_decomp hdisc⟩

end ErratumCor3_14AndThm3_16

section Erratum2And3Localization

private abbrev ProdZ2Z3 : Type :=
  KrasnerProd (DiscreteHyper (ZMod 2)) (DiscreteHyper (ZMod 3))

private def prodIdemp : ProdZ2Z3 := ⟨⟨1⟩, ⟨0⟩⟩

private def prodSubmonoid : Submonoid ProdZ2Z3 :=
  Submonoid.powers prodIdemp

private lemma prodIdemp_pow_succ (n : ℕ) : prodIdemp ^ (n + 1) = prodIdemp := by
  induction n with
  | zero => simp [prodIdemp]
  | succ k ih =>
    rw [pow_succ, ih]
    ext <;> simp [prodIdemp]

private lemma prodZ2Z3_not_irreducible : ¬ IrreducibleSpace (Spec ProdZ2Z3) := by
  rw [KrasnerSpectrum.irreducibleSpace_iff_nilradical_isPrime]
  intro hnil
  have hmul : prodIdemp * (⟨⟨0⟩, ⟨1⟩⟩ : ProdZ2Z3) ∈ Hyperideal.nilradical ProdZ2Z3 := by
    have h0 : prodIdemp * (⟨⟨0⟩, ⟨1⟩⟩ : ProdZ2Z3) = 0 := by
      ext <;> simp [prodIdemp]
    rw [h0]
    exact (Hyperideal.nilradical ProdZ2Z3).zero_mem
  rcases (Hyperideal.isPrime_iff_mem_mul.mp hnil).2 prodIdemp ⟨⟨0⟩, ⟨1⟩⟩ hmul with h1 | h2
  · rcases Hyperideal.mem_nilradical_iff.mp h1 with ⟨n, hn⟩
    cases n with
    | zero =>
      rw [pow_zero] at hn
      exact zero_ne_one (congrArg (fun p : ProdZ2Z3 ↦ p.fst.val) hn).symm
    | succ k =>
      rw [prodIdemp_pow_succ] at hn
      exact one_ne_zero (congrArg (fun p : ProdZ2Z3 ↦ p.fst.val) hn)
  · rcases Hyperideal.mem_nilradical_iff.mp h2 with ⟨n, hn⟩
    have hpow : ∀ m : ℕ, (⟨⟨0⟩, ⟨1⟩⟩ : ProdZ2Z3) ^ (m + 1) = ⟨⟨0⟩, ⟨1⟩⟩ := by
      intro m
      induction m with
      | zero => simp
      | succ d ih => rw [pow_succ, ih]; ext <;> simp
    cases n with
    | zero =>
      rw [pow_zero] at hn
      exact zero_ne_one (congrArg (fun p : ProdZ2Z3 ↦ p.snd.val) hn).symm
    | succ k =>
      rw [hpow k] at hn
      exact one_ne_zero (congrArg (fun p : ProdZ2Z3 ↦ p.snd.val) hn)

private lemma prodZ2Z3_not_connected : ¬ ConnectedSpace (Spec ProdZ2Z3) := by
  have hidemp : IsNontrivialIdempotent
      (Hyperideal.mkQ (Hyperideal.nilradical ProdZ2Z3) prodIdemp) := by
    refine ⟨?_, ?_, ?_⟩
    · change Hyperideal.mkQ _ (prodIdemp * prodIdemp) = Hyperideal.mkQ _ prodIdemp
      have hsq : prodIdemp * prodIdemp = prodIdemp := by ext <;> simp [prodIdemp]
      rw [hsq]
    · intro h0
      have hnil := Hyperideal.mkQ_eq_zero_iff.mp h0
      rcases Hyperideal.mem_nilradical_iff.mp hnil with ⟨n, hn⟩
      cases n with
      | zero =>
        rw [pow_zero] at hn
        exact zero_ne_one (congrArg (fun p : ProdZ2Z3 ↦ p.fst.val) hn).symm
      | succ k =>
        rw [prodIdemp_pow_succ] at hn
        exact one_ne_zero (congrArg (fun p : ProdZ2Z3 ↦ p.fst.val) hn)
    · intro h1
      change Hyperideal.mkQ _ prodIdemp = Hyperideal.mkQ _ 1 at h1
      rcases AddSubhypergroup.quotientRel_iff.mp (_root_.Quotient.exact h1) with ⟨u, hu, hunil⟩
      have hu2 : u.snd.val = (-1 : ZMod 3) :=
        DiscreteHyper.ext_iff.mp (Set.mem_singleton_iff.mp (by simpa [prodIdemp] using hu.2))
      rcases Hyperideal.mem_nilradical_iff.mp hunil with ⟨n, hn⟩
      have hpow_snd : ∀ m : ℕ, (u ^ m).snd.val = (-1 : ZMod 3) ^ m := by
        intro m
        induction m with
        | zero => simp
        | succ k ih =>
          rw [pow_succ, pow_succ]
          change (u ^ k).snd.val * u.snd.val = (-1 : ZMod 3) ^ k * (-1 : ZMod 3)
          rw [ih, hu2]
      have h0_snd : (u ^ n).snd.val = 0 := congrArg (fun p : ProdZ2Z3 ↦ p.snd.val) hn
      rw [hpow_snd n] at h0_snd
      have hne : ∀ m : ℕ, (-1 : ZMod 3) ^ m ≠ 0 := by
        intro m
        have hpm : (-1 : ZMod 3) ^ m = 1 ∨ (-1 : ZMod 3) ^ m = -1 := by
          induction m with
          | zero => exact Or.inl rfl
          | succ d ihd =>
            rw [pow_succ]
            rcases ihd with h | h <;> rw [h] <;> decide
        rcases hpm with h | h <;> rw [h] <;> decide
      exact hne n h0_snd
  obtain ⟨I, J, _, _, hItop, hJtop, ⟨heqv⟩⟩ :=
    lem3_15_lift_idempotent_nilradical_decomp ⟨_, hidemp⟩
  obtain ⟨MI, hMI, hIMI⟩ := Hyperideal.exists_le_isMaximal hItop
  obtain ⟨MJ, hMJ, hJMJ⟩ := Hyperideal.exists_le_isMaximal hJtop
  have hneI : Nonempty (Spec (ProdZ2Z3 ⧸ I)) :=
    ⟨(KrasnerSpectrum.quotientHomeomorphZeroLocus I).symm ⟨⟨MI, hMI.isPrime⟩, hIMI⟩⟩
  have hneJ : Nonempty (Spec (ProdZ2Z3 ⧸ J)) :=
    ⟨(KrasnerSpectrum.quotientHomeomorphZeroLocus J).symm ⟨⟨MJ, hMJ.isPrime⟩, hJMJ⟩⟩
  intro hconn
  exact sum_not_connectedSpace hneI hneJ (heqv.connectedSpace_iff.mpr hconn)

private lemma prodLoc_subsingleton :
    Subsingleton (Spec (KrasnerLocalization prodSubmonoid)) := by
  refine ⟨fun Q₁ Q₂ ↦ ?_⟩
  apply KrasnerSpectrum.ext
  ext z
  revert z
  refine KrasnerLocalization.ind fun a s ↦ ?_
  have hrel : ∀ x : ProdZ2Z3,
      KrasnerLocalization.mk prodSubmonoid x s =
        KrasnerLocalization.mk prodSubmonoid ⟨x.fst, ⟨0⟩⟩ s := by
    intro x
    rw [KrasnerLocalization.mk_eq_mk_iff]
    refine ⟨⟨prodIdemp, ⟨1, pow_one _⟩⟩, ?_⟩
    ext <;> simp [prodIdemp]
  have hunit_or_zero : ∀ u : DiscreteHyper (ZMod 2), u = 0 ∨ u = 1 := by
    rintro ⟨v⟩
    fin_cases v
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hunit_or_zero a.fst with ha0 | ha1
  · have h0 : KrasnerLocalization.mk prodSubmonoid a s = 0 := by
      rw [hrel a, ha0]
      change KrasnerLocalization.mk prodSubmonoid 0 s = KrasnerLocalization.mk prodSubmonoid 0 1
      rw [KrasnerLocalization.mk_eq_mk_iff]
      exact ⟨1, by simp⟩
    rw [h0]
    exact ⟨fun _ ↦ Q₂.asHyperideal.zero_mem, fun _ ↦ Q₁.asHyperideal.zero_mem⟩
  · have hunit : IsUnit (KrasnerLocalization.mk prodSubmonoid a s) := by
      have heq1 : KrasnerLocalization.mk prodSubmonoid a s =
          KrasnerLocalization.mk prodSubmonoid 1 s := by
        rw [hrel a, ha1, hrel 1]
        rfl
      rw [heq1]
      have hmul : KrasnerLocalization.mk prodSubmonoid 1 s *
          KrasnerLocalization.mk prodSubmonoid (s : ProdZ2Z3) 1 = 1 := by
        change KrasnerLocalization.mk prodSubmonoid (1 * (s : ProdZ2Z3)) (s * 1) =
          KrasnerLocalization.mk prodSubmonoid 1 1
        rw [KrasnerLocalization.mk_eq_mk_iff]
        refine ⟨1, ?_⟩
        simp [mul_comm]
      have hmul' : KrasnerLocalization.mk prodSubmonoid (s : ProdZ2Z3) 1 *
          KrasnerLocalization.mk prodSubmonoid 1 s = 1 := by
        rw [mul_comm]
        exact hmul
      exact ⟨⟨KrasnerLocalization.mk prodSubmonoid 1 s,
        KrasnerLocalization.mk prodSubmonoid (s : ProdZ2Z3) 1, hmul, hmul'⟩, rfl⟩
    have hnot1 : KrasnerLocalization.mk prodSubmonoid a s ∉ Q₁.asHyperideal := by
      intro hm
      rcases hunit with ⟨u, hu_eq⟩
      rw [← hu_eq] at hm
      have h1 : (1 : KrasnerLocalization prodSubmonoid) ∈ Q₁.asHyperideal := by
        have hmul := Q₁.asHyperideal.mul_right_mem (↑u⁻¹ : KrasnerLocalization prodSubmonoid) hm
        rwa [Units.mul_inv] at hmul
      exact Q₁.isPrime.1 (Hyperideal.eq_top_iff_one_mem.mpr h1)
    have hnot2 : KrasnerLocalization.mk prodSubmonoid a s ∉ Q₂.asHyperideal := by
      intro hm
      rcases hunit with ⟨u, hu_eq⟩
      rw [← hu_eq] at hm
      have h1 : (1 : KrasnerLocalization prodSubmonoid) ∈ Q₂.asHyperideal := by
        have hmul := Q₂.asHyperideal.mul_right_mem (↑u⁻¹ : KrasnerLocalization prodSubmonoid) hm
        rwa [Units.mul_inv] at hmul
      exact Q₂.isPrime.1 (Hyperideal.eq_top_iff_one_mem.mpr h1)
    exact ⟨fun hm ↦ absurd hm hnot1, fun hm ↦ absurd hm hnot2⟩

private lemma prodLoc_nonempty :
    Nonempty (Spec (KrasnerLocalization prodSubmonoid)) := by
  have h10 : (1 : KrasnerLocalization prodSubmonoid) ≠ 0 := by
    intro h
    change KrasnerLocalization.mk prodSubmonoid 1 1 =
      KrasnerLocalization.mk prodSubmonoid 0 1 at h
    rw [KrasnerLocalization.mk_eq_mk_iff] at h
    rcases h with ⟨t, ht⟩
    have ht1 : (t : ProdZ2Z3).fst.val = 0 := by
      have := congrArg (fun p : ProdZ2Z3 ↦ p.fst.val) ht
      simpa using this
    rcases t.2 with ⟨n, hn⟩
    dsimp only at hn
    cases n with
    | zero =>
      rw [pow_zero] at hn
      have : (t : ProdZ2Z3).fst.val = 1 :=
        (congrArg (fun p : ProdZ2Z3 ↦ p.fst.val) hn).symm
      rw [ht1] at this
      exact zero_ne_one this
    | succ k =>
      rw [prodIdemp_pow_succ] at hn
      have : (t : ProdZ2Z3).fst.val = 1 :=
        (congrArg (fun p : ProdZ2Z3 ↦ p.fst.val) hn).symm
      rw [ht1] at this
      exact zero_ne_one this
  obtain ⟨M, hM, _⟩ := Hyperideal.exists_le_isMaximal
    (I := (⊥ : Hyperideal (KrasnerLocalization prodSubmonoid)))
    (fun htop ↦ h10 (Hyperideal.mem_bot.mp
      (htop ▸ trivial : (1 : KrasnerLocalization prodSubmonoid) ∈ ⊥)))
  exact ⟨⟨M, hM.isPrime⟩⟩

private lemma prodLoc_irreducible :
    IrreducibleSpace (Spec (KrasnerLocalization prodSubmonoid)) := by
  rw [KrasnerSpectrum.irreducibleSpace_iff_nilradical_isPrime]
  obtain ⟨P₀⟩ := prodLoc_nonempty
  have hnil_eq : Hyperideal.nilradical (KrasnerLocalization prodSubmonoid) = P₀.asHyperideal := by
    rw [Hyperideal.nilradical_eq_sInf]
    refine le_antisymm (sInf_le P₀.isPrime) (le_sInf fun Q hQ ↦ ?_)
    have heq : (⟨Q, hQ⟩ : Spec (KrasnerLocalization prodSubmonoid)) = P₀ :=
      prodLoc_subsingleton.elim _ _
    exact (congrArg KrasnerSpectrum.asHyperideal heq).ge
  rw [hnil_eq]
  exact P₀.isPrime

/-- **Counterexample (Proposition 3.30, lines 693–699 of `main.tex`)**:
For `R = KrasnerProd (DiscreteHyper (ZMod 2)) (DiscreteHyper (ZMod 3))` and
`S = Submonoid.powers ⟨⟨1⟩, ⟨0⟩⟩`, `Spec(S⁻¹R)` is irreducible whereas `Spec(R)` is not
irreducible. -/
theorem erratum2_prop3_33_counterexample :
    ∃ (R : Type) (_ : CommKrasnerHyperring R) (S : Submonoid R),
      IrreducibleSpace (Spec (KrasnerLocalization S)) ∧ ¬ IrreducibleSpace (Spec R) :=
  ⟨ProdZ2Z3, inferInstance, prodSubmonoid, prodLoc_irreducible, prodZ2Z3_not_irreducible⟩

/-- **Amended Formulation (Proposition 3.30)**: If `Spec(R)` is irreducible and `nil(R) ∩ S =
∅`, then
`Spec(S⁻¹R)` is irreducible; when `S` consists of non-zero-divisors modulo `nil(R)`, the
converse also holds (`prop3_33_localization_irreducible`). -/
theorem erratum2_prop3_33_repair {R : Type*} [CommKrasnerHyperring R] (S : Submonoid R) :
    (IrreducibleSpace (Spec R) ∧ Disjoint (Hyperideal.nilradical R : Set R) S →
      IrreducibleSpace (Spec (KrasnerLocalization S))) ∧
    ((∀ s : S, ∀ x : R, (s : R) * x ∈ Hyperideal.nilradical R → x ∈ Hyperideal.nilradical R) →
      (IrreducibleSpace (Spec R) ∧ Disjoint (Hyperideal.nilradical R : Set R) S ↔
        IrreducibleSpace (Spec (KrasnerLocalization S)))) :=
  prop3_33_localization_irreducible S

/-- **Counterexample, Direction `(←)` (Proposition 3.31, lines 705–710 of
`main.tex`)**: On `R = KrasnerProd (DiscreteHyper (ZMod 2)) (DiscreteHyper (ZMod 3))` localized
at `S = Submonoid.powers ⟨⟨1⟩, ⟨0⟩⟩`, `Spec(R)` is disconnected while `Spec(S⁻¹R)` is a
singleton and hence connected. -/
theorem erratum3_prop3_34_counterexample_mpr :
    ∃ (R : Type) (_ : CommKrasnerHyperring R) (S : Submonoid R),
      ¬ ConnectedSpace (Spec R) ∧ ConnectedSpace (Spec (KrasnerLocalization S)) :=
  ⟨ProdZ2Z3, inferInstance, prodSubmonoid, prodZ2Z3_not_connected,
    { toNonempty := prodLoc_nonempty
      toPreconnectedSpace := ⟨fun _ _ _ _ _ ⟨x, _, hxu⟩ ⟨y, _, hyv⟩ ↦
        ⟨x, trivial, hxu, prodLoc_subsingleton.elim x y ▸ hyv⟩⟩ }⟩

private def quadSubring : Subring (ℤ × ℤ) where
  carrier := {p : ℤ × ℤ | (2 : ℤ) ∣ p.2 - p.1}
  zero_mem' := ⟨0, by norm_num⟩
  one_mem' := ⟨0, by norm_num⟩
  add_mem' {a b} ha hb := by
    rcases ha with ⟨k₁, hk₁⟩
    rcases hb with ⟨k₂, hk₂⟩
    exact ⟨k₁ + k₂, by dsimp; linarith⟩
  neg_mem' {a} ha := by
    rcases ha with ⟨k, hk⟩
    exact ⟨-k, by dsimp; linarith⟩
  mul_mem' {a b} ha hb := by
    rcases ha with ⟨k₁, hk₁⟩
    rcases hb with ⟨k₂, hk₂⟩
    refine ⟨a.1 * k₂ + b.2 * k₁, ?_⟩
    dsimp
    calc
      a.2 * b.2 - a.1 * b.1 = a.1 * (b.2 - b.1) + b.2 * (a.2 - a.1) := by ring
      _ = a.1 * (2 * k₂) + b.2 * (2 * k₁) := by rw [hk₁, hk₂]
      _ = 2 * (a.1 * k₂ + b.2 * k₁) := by ring

private abbrev QuadRing : Type := quadSubring

private lemma quad_connected : ConnectedSpace (Spec (DiscreteHyper QuadRing)) := by
  by_contra hdisc
  obtain ⟨I, J, hco, hmul_nil, hItop, hJtop, _⟩ :=
    thm3_16_disconnected_decomp (R := DiscreteHyper QuadRing) hdisc
  have h1 : (1 : DiscreteHyper QuadRing) ∈ I ⊔ J := by rw [hco]; trivial
  rcases Hyperideal.mem_sup_iff.mp h1 with ⟨⟨a⟩, haI, ⟨b⟩, hbJ, h1ab⟩
  have hab1 : a + b = 1 := (DiscreteHyper.ext_iff.mp h1ab).symm
  have hab_mul : (⟨a⟩ : DiscreteHyper QuadRing) * ⟨b⟩ ∈ Hyperideal.nilradical _ :=
    hmul_nil (Hyperideal.mem_mul_iff.mpr
      ⟨[(⟨a⟩, ⟨b⟩)], List.cons_ne_nil _ _, fun p hp ↦ by
        rcases List.mem_singleton.mp hp with rfl; exact ⟨haI, hbJ⟩, by simp⟩)
  rcases Hyperideal.mem_nilradical_iff.mp hab_mul with ⟨n, hpow⟩
  have hab_pow0 : (a * b) ^ n = 0 := DiscreteHyper.ext_iff.mp hpow
  have h1_mul : (a.1.1 * b.1.1) ^ n = 0 :=
    congrArg (fun x : QuadRing ↦ x.1.1) hab_pow0
  have h2_mul : (a.1.2 * b.1.2) ^ n = 0 :=
    congrArg (fun x : QuadRing ↦ x.1.2) hab_pow0
  have h1_sum : a.1.1 + b.1.1 = 1 := congrArg (fun x : QuadRing ↦ x.1.1) hab1
  have h2_sum : a.1.2 + b.1.2 = 1 := congrArg (fun x : QuadRing ↦ x.1.2) hab1
  have int_mul_pow_eq_zero : ∀ {x y : ℤ} {m : ℕ}, (x * y) ^ m = 0 → x = 0 ∨ y = 0 := by
    intro x y m hm
    induction m with
    | zero => simp at hm
    | succ d ih =>
      rw [pow_succ, mul_eq_zero] at hm
      rcases hm with hd | hxy
      · exact ih hd
      · exact mul_eq_zero.mp hxy
  have ha1_cases : a.1.1 = 0 ∨ a.1.1 = 1 := by
    rcases int_mul_pow_eq_zero h1_mul with ha0 | hb0
    · exact Or.inl ha0
    · exact Or.inr (by linarith)
  have ha2_cases : a.1.2 = 0 ∨ a.1.2 = 1 := by
    rcases int_mul_pow_eq_zero h2_mul with ha2 | hb2
    · exact Or.inl ha2
    · exact Or.inr (by linarith)
  obtain ⟨k, hk⟩ := a.2
  rcases ha1_cases with ha0 | ha1 <;> rcases ha2_cases with ha2 | ha21
  · have ha_eq0 : a = 0 := Subtype.ext (Prod.ext ha0 ha2)
    have hb_eq1 : b = 1 := by rw [ha_eq0, zero_add] at hab1; exact hab1
    apply hJtop
    apply Hyperideal.eq_top_iff_one_mem.mpr
    have hb1 : (⟨b⟩ : DiscreteHyper QuadRing) = 1 := DiscreteHyper.ext hb_eq1
    rwa [hb1] at hbJ
  · omega
  · omega
  · have hb1_0 : b.1.1 = 0 := by linarith
    have hb2_0 : b.1.2 = 0 := by linarith
    have hb_eq0 : b = 0 := Subtype.ext (Prod.ext hb1_0 hb2_0)
    have ha_eq1 : a = 1 := by rw [hb_eq0, add_zero] at hab1; exact hab1
    apply hItop
    apply Hyperideal.eq_top_iff_one_mem.mpr
    have ha1' : (⟨a⟩ : DiscreteHyper QuadRing) = 1 := DiscreteHyper.ext ha_eq1
    rwa [ha1'] at haI

private def quadTwoVal : QuadRing :=
  ⟨(2, 2), ⟨0, by norm_num⟩⟩

private def quadXVal : QuadRing :=
  ⟨(0, 2), ⟨1, by norm_num⟩⟩

private def quadYVal : QuadRing :=
  ⟨(-2, 0), ⟨1, by norm_num⟩⟩

private def quadSubmonoid : Submonoid (DiscreteHyper QuadRing) :=
  Submonoid.powers ⟨quadTwoVal⟩

private lemma quadTwoVal_pow (m : ℕ) :
    ((⟨quadTwoVal⟩ : DiscreteHyper QuadRing) ^ m).val = ((2 : ℤ) ^ m, (2 : ℤ) ^ m) := by
  induction m with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ]
    ext
    · change ((⟨quadTwoVal⟩ : DiscreteHyper QuadRing) ^ k).val.1.1 * 2 = (2 : ℤ) ^ (k + 1)
      rw [congrArg Prod.fst ih, pow_succ]
    · change ((⟨quadTwoVal⟩ : DiscreteHyper QuadRing) ^ k).val.1.2 * 2 = (2 : ℤ) ^ (k + 1)
      rw [congrArg Prod.snd ih, pow_succ]

private lemma quadLoc_not_connected :
    ¬ ConnectedSpace (Spec (KrasnerLocalization quadSubmonoid)) := by
  let xElem : DiscreteHyper QuadRing := ⟨quadXVal⟩
  let sTwo : quadSubmonoid := ⟨⟨quadTwoVal⟩, 1, pow_one _⟩
  let u : KrasnerLocalization quadSubmonoid := KrasnerLocalization.mk quadSubmonoid xElem sTwo
  have hu_idem : u * u = u := by
    change KrasnerLocalization.mk quadSubmonoid (xElem * xElem) (sTwo * sTwo) =
      KrasnerLocalization.mk quadSubmonoid xElem sTwo
    rw [KrasnerLocalization.mk_eq_mk_iff]
    refine ⟨1, ?_⟩
    apply DiscreteHyper.ext
    apply Subtype.ext
    ext <;> simp [xElem, sTwo, quadXVal, quadTwoVal]
  have hu_pow_succ : ∀ n : ℕ, u ^ (n + 1) = u := by
    intro n
    induction n with
    | zero => simp
    | succ k ih => rw [pow_succ, ih, hu_idem]
  have hidemp : IsNontrivialIdempotent
      (Hyperideal.mkQ (Hyperideal.nilradical (KrasnerLocalization quadSubmonoid)) u) := by
    refine ⟨?_, ?_, ?_⟩
    · change Hyperideal.mkQ _ (u * u) = Hyperideal.mkQ _ u
      rw [hu_idem]
    · intro h0
      rcases Hyperideal.mem_nilradical_iff.mp (Hyperideal.mkQ_eq_zero_iff.mp h0) with ⟨n, hn⟩
      cases n with
      | zero =>
        rw [pow_zero] at hn
        change KrasnerLocalization.mk quadSubmonoid 1 1 =
          KrasnerLocalization.mk quadSubmonoid 0 1 at hn
        rw [KrasnerLocalization.mk_eq_mk_iff] at hn
        rcases hn with ⟨t, ht⟩
        rcases t.2 with ⟨m, hm⟩
        have ht1 : (t : DiscreteHyper QuadRing).val.1.1 = 0 := by
          simpa using congrArg (fun z : DiscreteHyper QuadRing ↦ z.val.1.1) ht
        have hm1 : ((⟨quadTwoVal⟩ : DiscreteHyper QuadRing) ^ m).val.1.1 =
            (t : DiscreteHyper QuadRing).val.1.1 :=
          congrArg (fun z : DiscreteHyper QuadRing ↦ z.val.1.1) hm
        rw [← hm1, congrArg Prod.fst (quadTwoVal_pow m)] at ht1
        simp at ht1
      | succ k =>
        rw [hu_pow_succ] at hn
        change KrasnerLocalization.mk quadSubmonoid xElem sTwo =
          KrasnerLocalization.mk quadSubmonoid 0 1 at hn
        rw [KrasnerLocalization.mk_eq_mk_iff] at hn
        rcases hn with ⟨t, ht⟩
        rcases t.2 with ⟨m, hm⟩
        have ht2 : (t : DiscreteHyper QuadRing).val.1.2 * 2 = 0 := by
          simpa [xElem, quadXVal] using congrArg (fun z : DiscreteHyper QuadRing ↦ z.val.1.2) ht
        have hm2 : ((⟨quadTwoVal⟩ : DiscreteHyper QuadRing) ^ m).val.1.2 =
            (t : DiscreteHyper QuadRing).val.1.2 :=
          congrArg (fun z : DiscreteHyper QuadRing ↦ z.val.1.2) hm
        rw [← hm2, congrArg Prod.snd (quadTwoVal_pow m)] at ht2
        simp at ht2
    · intro h1
      change Hyperideal.mkQ _ u = Hyperideal.mkQ _ 1 at h1
      rcases AddSubhypergroup.quotientRel_iff.mp (_root_.Quotient.exact h1) with ⟨v, hv, hvnil⟩
      rcases Hyperideal.mem_nilradical_iff.mp hvnil with ⟨n, hvn⟩
      change v ∈ HyperAdd.hadd (KrasnerLocalization.mk quadSubmonoid xElem sTwo)
        (KrasnerLocalization.mk quadSubmonoid (-1) 1) at hv
      rw [KrasnerLocalization.mem_hadd_mk_iff] at hv
      rcases hv with ⟨z, hz, rfl⟩
      let yElem : DiscreteHyper QuadRing := ⟨quadYVal⟩
      have hz_eq : z = yElem := by
        apply DiscreteHyper.ext
        apply Subtype.ext
        have hz' : z.val = xElem.val * 1 + (-1 : QuadRing) * sTwo.1.val :=
          DiscreteHyper.ext_iff.mp (Set.mem_singleton_iff.mp hz)
        rw [hz']
        ext <;> simp [xElem, yElem, sTwo, quadXVal, quadYVal, quadTwoVal]
      subst hz_eq
      let w₀ := KrasnerLocalization.mk quadSubmonoid yElem (sTwo * 1)
      have hw₀_eq : w₀ = KrasnerLocalization.mk quadSubmonoid yElem sTwo := by
        simp [w₀]
      change w₀ ^ n = 0 at hvn
      rw [hw₀_eq, KrasnerLocalization.mk_pow] at hvn
      change KrasnerLocalization.mk quadSubmonoid (yElem ^ n) (sTwo ^ n) =
        KrasnerLocalization.mk quadSubmonoid 0 1 at hvn
      rw [KrasnerLocalization.mk_eq_mk_iff] at hvn
      rcases hvn with ⟨t, ht⟩
      rcases t.2 with ⟨m, hm⟩
      have hy_pow : ∀ d : ℕ, (yElem ^ d).val.1.1 = (-2 : ℤ) ^ d := by
        intro d
        induction d with
        | zero => rfl
        | succ k ih =>
          rw [pow_succ, pow_succ]
          change (yElem ^ k).val.1.1 * yElem.val.1.1 = (-2 : ℤ) ^ k * (-2 : ℤ)
          rw [ih]
          rfl
      have ht1 : (t : DiscreteHyper QuadRing).val.1.1 * (yElem ^ n).val.1.1 = 0 := by
        simpa using congrArg (fun z : DiscreteHyper QuadRing ↦ z.val.1.1) ht
      have hm1 : ((⟨quadTwoVal⟩ : DiscreteHyper QuadRing) ^ m).val.1.1 =
          (t : DiscreteHyper QuadRing).val.1.1 :=
        congrArg (fun z : DiscreteHyper QuadRing ↦ z.val.1.1) hm
      rw [← hm1, congrArg Prod.fst (quadTwoVal_pow m), hy_pow n] at ht1
      simp at ht1
  obtain ⟨I, J, _, _, hItop, hJtop, ⟨heqv⟩⟩ :=
    lem3_15_lift_idempotent_nilradical_decomp ⟨_, hidemp⟩
  obtain ⟨MI, hMI, hIMI⟩ := Hyperideal.exists_le_isMaximal hItop
  obtain ⟨MJ, hMJ, hJMJ⟩ := Hyperideal.exists_le_isMaximal hJtop
  have hneI : Nonempty (Spec (KrasnerLocalization quadSubmonoid ⧸ I)) :=
    ⟨(KrasnerSpectrum.quotientHomeomorphZeroLocus I).symm ⟨⟨MI, hMI.isPrime⟩, hIMI⟩⟩
  have hneJ : Nonempty (Spec (KrasnerLocalization quadSubmonoid ⧸ J)) :=
    ⟨(KrasnerSpectrum.quotientHomeomorphZeroLocus J).symm ⟨⟨MJ, hMJ.isPrime⟩, hJMJ⟩⟩
  intro hconn
  exact sum_not_connectedSpace hneI hneJ (heqv.connectedSpace_iff.mpr hconn)

/-- **Counterexample, Direction `(→)` (Proposition 3.31, lines 705–710 of
`main.tex`)**: On `R = DiscreteHyper {(a, b) ∈ ℤ × ℤ | 2 ∣ b - a}` localized at
`S = Submonoid.powers ⟨(2, 2)⟩`, `Spec(S⁻¹R)` is disconnected whereas `Spec(R)` is connected. -/
theorem erratum3_prop3_34_counterexample_mp :
    ∃ (R : Type) (_ : CommKrasnerHyperring R) (S : Submonoid R),
      ¬ ConnectedSpace (Spec (KrasnerLocalization S)) ∧ ConnectedSpace (Spec R) :=
  ⟨DiscreteHyper QuadRing, inferInstance, quadSubmonoid, quadLoc_not_connected, quad_connected⟩

/-- **Amended Formulation (Proposition 3.31)**: `Spec(S⁻¹R)` is disconnected if and only if
`(S⁻¹R) ⧸ nil(S⁻¹R)` admits a nontrivial idempotent (equivalently `Spec(S⁻¹R)` decomposes as
the disjoint union of two nonempty clopen subspaces `V(I) ⊔ V(J)`). -/
theorem erratum3_prop3_34_repair {R : Type*} [CommKrasnerHyperring R] (S : Submonoid R) :
    ((∃ q : KrasnerLocalization S ⧸ Hyperideal.nilradical (KrasnerLocalization S),
        IsNontrivialIdempotent q) →
      ¬ ConnectedSpace (Spec (KrasnerLocalization S))) ∧
    (∀ [Nontrivial (KrasnerLocalization S)],
      ¬ ConnectedSpace (Spec (KrasnerLocalization S)) →
        ∃ I J : Hyperideal (KrasnerLocalization S),
          AreComaximal I J ∧ I * J ≤ Hyperideal.nilradical (KrasnerLocalization S) ∧
            I ≠ ⊤ ∧ J ≠ ⊤ ∧
            Nonempty (Spec (KrasnerLocalization S ⧸ I) ⊕
              Spec (KrasnerLocalization S ⧸ J) ≃ₜ Spec (KrasnerLocalization S))) := by
  refine ⟨fun h hconn ↦ ?_, fun hdisc ↦ thm3_16_disconnected_decomp hdisc⟩
  obtain ⟨I, J, _, _, hItop, hJtop, ⟨heqv⟩⟩ := lem3_15_lift_idempotent_nilradical_decomp h
  obtain ⟨MI, hMI, hIMI⟩ := Hyperideal.exists_le_isMaximal hItop
  obtain ⟨MJ, hMJ, hJMJ⟩ := Hyperideal.exists_le_isMaximal hJtop
  have hneI : Nonempty (Spec (KrasnerLocalization S ⧸ I)) :=
    ⟨(KrasnerSpectrum.quotientHomeomorphZeroLocus I).symm ⟨⟨MI, hMI.isPrime⟩, hIMI⟩⟩
  have hneJ : Nonempty (Spec (KrasnerLocalization S ⧸ J)) :=
    ⟨(KrasnerSpectrum.quotientHomeomorphZeroLocus J).symm ⟨⟨MJ, hMJ.isPrime⟩, hJMJ⟩⟩
  exact sum_not_connectedSpace hneI hneJ (heqv.connectedSpace_iff.mpr hconn)

end Erratum2And3Localization

section Erratum4Theorem4_6

/-- **Counterexample (Theorem 4.13(ii), lines 1056–1070 of `main.tex`)**:
In the paper's own 8-element commutative Krasner hyperring `Ex8` (Section 4, lines 927–966), the
maximal hyperideal `ex8MaxNonNormal` defines a prime point `P₀ ∈ Spec(Ex8)` that does not
contain `γ*(0)` (`P₀ ∉ V(γ*(0))`), and its image under `Ex8 → DiscreteHyper (FundamentalRing Ex8)`
generates the entire unit hyperideal `⊤` (so `P₀ / γ*` is not a prime ideal of `Ex8 / γ*`). -/
theorem erratum4_thm4_6_counterexample :
    ∃ (R : Type) (_ : CommKrasnerHyperring R) (P : Spec R),
      P ∉ def3_3_V (gammaStarZero R : Set R) ∧
        Hyperideal.map (fundamentalRingUnitalHom R).toKrasnerHom P.asHyperideal = ⊤ := by
  let P₀ : Spec Ex8 :=
    ⟨ex8MaxNonNormal, ex8MaxNonNormal_isMaximal_and_not_normal.1.isPrime⟩
  refine ⟨Ex8, inferInstance, P₀, ?_, ?_⟩
  · intro hP₀
    exact ex8MaxNonNormal_isMaximal_and_not_normal.2
      (Hyperideal.isNormal_iff_gammaStarZero_le.mpr hP₀)
  · apply Hyperideal.eq_top_iff_one_mem.mpr
    have h1 : (1 : DiscreteHyper (FundamentalRing Ex8)) =
        ⟨FundamentalRing.mk (⟨1⟩ : Ex8)⟩ := rfl
    rw [h1]
    have hmem_image : (⟨FundamentalRing.mk (⟨1⟩ : Ex8)⟩ :
        DiscreteHyper (FundamentalRing Ex8)) ∈
        (fundamentalRingUnitalHom Ex8).toKrasnerHom '' (ex8MaxNonNormal : Set Ex8) := by
      refine ⟨(⟨7⟩ : Ex8), Or.inr (Or.inr (Or.inr rfl)), ?_⟩
      apply DiscreteHyper.ext
      change StronglyRegularRel.mk (gammaStar Ex8) (⟨7⟩ : Ex8) =
        StronglyRegularRel.mk (gammaStar Ex8) (⟨1⟩ : Ex8)
      rw [StronglyRegularRel.mk_eq_mk_iff]
      have hnorm : gammaStar Ex8 =
          StronglyRegularRel.ofNormalHyperideal (gammaStarZero Ex8)
            (gammaStar Ex8).zeroHyperideal_isNormal :=
        (StronglyRegularRel.ofNormalHyperideal_zeroHyperideal (gammaStar Ex8)).symm
      rw [hnorm, StronglyRegularRel.ofNormalHyperideal_apply (gammaStarZero Ex8)
          (gammaStar Ex8).zeroHyperideal_isNormal (⟨7⟩ : Ex8) ⟨1⟩,
        AddSubhypergroup.quotientRel_iff_mem_haddRight, mem_haddRight_iff, gammaStarZero_ex8]
      refine ⟨(⟨4⟩ : Ex8), Or.inr rfl, ?_⟩
      change (7 : Fin 8) ∈ ex8AddFin 4 1
      decide
    exact Hyperideal.subset_span hmem_image

/-- **Amended Formulation (Theorem 4.13(ii))**: When restricted to the closed locus `V(γ*(0))`
of normal prime
hyperideals, the quotient projection `P ↦ P / γ*` is well-defined and forms a natural
homeomorphism `Spec(DiscreteHyper (R / γ*)) ≃ₜ V(γ*(0))`
(`thm4_3_fundamentalRing_spectrum_homeomorph` and
`thm4_6_fundamentalRing_functoriality_and_naturality`). -/
theorem erratum4_thm4_6_repair {R : Type*} {S : Type*}
    [CommKrasnerHyperring R] [CommKrasnerHyperring S] (f : UnitalKrasnerHom R S) :
    (Set.range (KrasnerSpectrum.comap (fundamentalRingUnitalHom R)) =
        def3_3_V (gammaStarZero R : Set R)) ∧
      (∀ y : Spec (DiscreteHyper (FundamentalRing S)),
        KrasnerSpectrum.comap f
            (KrasnerSpectrum.comap (fundamentalRingUnitalHom S) y) =
          KrasnerSpectrum.comap (fundamentalRingUnitalHom R)
            (KrasnerSpectrum.comap
              ((FundamentalRing.map f.toKrasnerHom f.map_one).toUnitalKrasnerHom) y)) :=
  ⟨thm4_3_range_comap_fundamentalRing R,
    (thm4_6_fundamentalRing_functoriality_and_naturality f (UnitalKrasnerHom.id S)).2.2⟩

end Erratum4Theorem4_6

end Papers.arxiv_2502_15748
