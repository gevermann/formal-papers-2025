module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weixi Chen, Mee Seong Im, Mikhail Khovanov,
   Catherine Lillja, Nicolas Rugo, "Pairs of eventually constant maps and nilpotent pairs",
   arXiv:2512.03367 (v1), https://arxiv.org/abs/2512.03367v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_03367.MainEnumeration

/-!
# Length-$l$ Balanced Triples and Concrete Finite-Field Benchmarks

This module formalizes the enumeration of balanced triples of prescribed cyclic length $\ell$ from
Section 3.3 of `arXiv:2512.03367v1` under standard Lean axioms, together with concrete
finite-field benchmarks:

- `BalancedTripleOfLength`: triples $(f, g, v) \in \mathcal{N}(V, W) \times V$ with $v$ balanced
  and $\dim_K (g \circ f)[v] = \ell$.
- `balancedTripleOfLengthEquivSigma`: explicit fiber equivalence over equal-dimension subspace pairs
  $(U_1, W_1)$ with $\dim_K U_1 = \dim_K W_1 = \ell$.
- `natCard_balancedTripleOfLength_rat_eq` and `natCard_balancedTripleOfLength_rat_eq_qBinom`:
  unconditional rational enumeration formulas over any finite field $K$.
- `concrete_benchmarks_zmod_two_fin_two_fin_three` and
  `concrete_length_counts_zmod_two_fin_two_fin_one`: concrete numerical checks over $\mathbb{F}_2$.

## Main declarations

- `Papers.arxiv_2512_03367.BalancedTripleOfLength`
- `Papers.arxiv_2512_03367.balancedTripleOfLengthEquivSigma`
- `Papers.arxiv_2512_03367.natCard_balancedTripleOfLength_rat_eq`
- `Papers.arxiv_2512_03367.natCard_balancedTripleOfLength_rat_eq_qBinom`
- `Papers.arxiv_2512_03367.concrete_benchmarks_zmod_two_fin_two_fin_three`
- `Papers.arxiv_2512_03367.concrete_length_counts_zmod_two_fin_two_fin_one`

## Source correspondence

Corresponds to Section 3.3, Remark 3.21 (lines 951--959) of `arXiv:2512.03367v1`
(`main.tex`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_03367

private lemma natCard_linearMap_eq_pow_lt {K X Y : Type*} [Field K] [Fintype K]
    [AddCommGroup X] [Module K X] [FiniteDimensional K X]
    [AddCommGroup Y] [Module K Y] [FiniteDimensional K Y] :
    Nat.card (X →ₗ[K] Y) = Fintype.card K ^ (Module.finrank K X * Module.finrank K Y) := by
  let e : (X →ₗ[K] Y) ≃ₗ[K] Matrix (Fin (Module.finrank K Y)) (Fin (Module.finrank K X)) K :=
    LinearMap.toMatrix (Module.finBasis K X) (Module.finBasis K Y)
  let ec : Matrix (Fin (Module.finrank K Y)) (Fin (Module.finrank K X)) K ≃
      (Fin (Module.finrank K Y) × Fin (Module.finrank K X) → K) :=
    (Equiv.curry _ _ _).symm
  rw [Nat.card_congr (e.toEquiv.trans ec), Nat.card_fun, Nat.card_prod, Nat.card_eq_fintype_card,
    Nat.card_fin, Nat.card_fin, mul_comm]


section LengthLBalancedTriples

/-- Carrier of length-$\ell$ balanced triples: $(f, g, v) \in \mathcal{N}(V, W) \times V$ such
that $v$ is balanced for $(f, g)$ and $\dim_K (g \circ f)[v] = \ell$. -/
abbrev BalancedTripleOfLength (K V W : Type*) [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (ℓ : ℕ) :=
  {t : (V →ₗ[K] W) × (W →ₗ[K] V) × V //
    IsNilpotentPair t.1 t.2.1 ∧ IsBalanced t.1 t.2.1 t.2.2 ∧
      Module.finrank K (cyclicSubspace (t.2.1.comp t.1) t.2.2) = ℓ}

private lemma pow_restrict_apply_me {K V W : Type*} [Semiring K] [AddCommMonoid V] [Module K V]
    [AddCommMonoid W] [Module K W] (f : V →ₗ[K] W) (g : W →ₗ[K] V)
    (U₁ : Submodule K V) (W₁ : Submodule K W) (hf : ∀ x ∈ U₁, f x ∈ W₁)
    (hg : ∀ y ∈ W₁, g y ∈ U₁) (k : ℕ) (x : U₁) :
    ((((restrictLinearMap g W₁ U₁ hg).comp (restrictLinearMap f U₁ W₁ hf)) ^ k) x : V) =
      ((g.comp f) ^ k) (x : V) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp, LinearMap.comp_apply,
      LinearMap.comp_apply, coe_restrictLinearMap_apply, coe_restrictLinearMap_apply, ih]

private lemma cyclicSubspace_restrict_top_me {K V W : Type*} [Field K] [AddCommGroup V]
    [Module K V] [AddCommGroup W] [Module K W] (f : V →ₗ[K] W) (g : W →ₗ[K] V) (v : V)
    (hf : ∀ x ∈ cyclicSubspace (g.comp f) v, f x ∈ cyclicSubspace (f.comp g) (f v))
    (hg : ∀ y ∈ cyclicSubspace (f.comp g) (f v), g y ∈ cyclicSubspace (g.comp f) v) :
    cyclicSubspace
      ((restrictLinearMap g _ _ hg).comp (restrictLinearMap f _ _ hf))
      ⟨v, mem_cyclicSubspace_self (g.comp f) v⟩ = ⊤ := by
  let U₁ := cyclicSubspace (g.comp f) v
  let W₁ := cyclicSubspace (f.comp g) (f v)
  let u₁ : U₁ := ⟨v, mem_cyclicSubspace_self (g.comp f) v⟩
  let T₁ := (restrictLinearMap g W₁ U₁ hg).comp (restrictLinearMap f U₁ W₁ hf)
  rw [eq_top_iff]
  rintro ⟨x, hx⟩ -
  have hle : U₁ ≤ (cyclicSubspace T₁ u₁).map U₁.subtype := by
    change cyclicSubspace (g.comp f) v ≤ (cyclicSubspace T₁ u₁).map U₁.subtype
    rw [cyclicSubspace_def]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨k, rfl⟩
    exact ⟨(T₁ ^ k) u₁, pow_apply_mem_cyclicSubspace T₁ u₁ k,
      pow_restrict_apply_me f g U₁ W₁ hf hg k u₁⟩
  obtain ⟨y, hy, hyx⟩ := hle hx
  exact (Subtype.ext hyx : y = ⟨x, hx⟩) ▸ hy

private lemma cyclicSubspace_eq_of_restrict_top_me {K V W : Type*} [Field K] [AddCommGroup V]
    [Module K V] [AddCommGroup W] [Module K W] (f : V →ₗ[K] W) (g : W →ₗ[K] V)
    (U₁ : Submodule K V) (W₁ : Submodule K W) (hf : ∀ x ∈ U₁, f x ∈ W₁)
    (hg : ∀ y ∈ W₁, g y ∈ U₁) (u₁ : U₁)
    (htop : cyclicSubspace ((restrictLinearMap g W₁ U₁ hg).comp (restrictLinearMap f U₁ W₁ hf))
      u₁ = ⊤) :
    cyclicSubspace (g.comp f) (u₁ : V) = U₁ := by
  let T₁ := (restrictLinearMap g W₁ U₁ hg).comp (restrictLinearMap f U₁ W₁ hf)
  refine le_antisymm ((cyclicSubspace_le_iff fun x hx ↦ hg (f x) (hf x hx)).mpr u₁.2) fun x hx ↦ ?_
  have hmap : (cyclicSubspace T₁ u₁).map U₁.subtype ≤ cyclicSubspace (g.comp f) (u₁ : V) := by
    rw [cyclicSubspace_def, Submodule.map_span]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨y, ⟨k, rfl⟩, rfl⟩
    change ((T₁ ^ k) u₁ : V) ∈ cyclicSubspace (g.comp f) (u₁ : V)
    rw [pow_restrict_apply_me f g U₁ W₁ hf hg k u₁]
    exact pow_apply_mem_cyclicSubspace (g.comp f) (u₁ : V) k
  exact hmap ⟨⟨x, hx⟩, htop ▸ trivial, rfl⟩

private lemma mapsTo_cyclicSubspace_left_lt {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (f : V →ₗ[K] W) (g : W →ₗ[K] V) (v : V) :
    (∀ x ∈ cyclicSubspace (g.comp f) v, f x ∈ cyclicSubspace (f.comp g) (f v)) ∧
      (∀ y ∈ cyclicSubspace (f.comp g) (f v), g y ∈ cyclicSubspace (g.comp f) v) := by
  refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · rw [← map_cyclicSubspace_comp f g v]
    exact Submodule.mem_map_of_mem hx
  · have hmap : (cyclicSubspace (f.comp g) (f v)).map g ≤ cyclicSubspace (g.comp f) v := by
      rw [map_cyclicSubspace_comp g f (f v)]
      exact cyclicSubspace_le_of_mem (apply_mem_cyclicSubspace (mem_cyclicSubspace_self _ v))
    exact hmap (Submodule.mem_map_of_mem hy)

/-- Explicit equivalence between `BalancedTripleOfLength K V W ℓ` and the sigma bundle over
subspace pairs `(U₁, W₁)` of equal dimension `ℓ`. -/
noncomputable def balancedTripleOfLengthEquivSigma {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] (ℓ : ℕ) :
    BalancedTripleOfLength K V W ℓ ≃
      (UW : {p : Submodule K V × Submodule K W //
          Module.finrank K p.1 = ℓ ∧ Module.finrank K p.2 = ℓ}) ×
        (BalancedSubspaceFiber UW.1.1 UW.1.2) :=
  let S := {p : Submodule K V × Submodule K W //
    Module.finrank K p.1 = ℓ ∧ Module.finrank K p.2 = ℓ}
  { toFun := fun t ↦
      let f := t.1.1
      let g := t.1.2.1
      let v := t.1.2.2
      let U₁ := cyclicSubspace (g.comp f) v
      let W₁ := cyclicSubspace (f.comp g) (f v)
      have hf : ∀ x ∈ U₁, f x ∈ W₁ := (mapsTo_cyclicSubspace_left_lt f g v).1
      have hg : ∀ y ∈ W₁, g y ∈ U₁ := (mapsTo_cyclicSubspace_left_lt f g v).2
      have hbij : Function.Bijective (restrictLinearMap f U₁ W₁ hf) := by
        have hfeq : restrictLinearMap f U₁ W₁ hf = cyclicMapRestrict f g v :=
          LinearMap.ext fun x ↦ Subtype.ext
            ((coe_restrictLinearMap_apply f U₁ W₁ hf x).trans
              (coe_cyclicMapRestrict_apply f g v x).symm)
        rw [hfeq]
        exact (isBalanced_iff_bijective_cyclicMapRestrict t.2.1 v).mp t.2.2.1
      have hW₁ : Module.finrank K W₁ = ℓ := by
        rw [← (isBalanced_def f g v).mp t.2.2.1]
        exact t.2.2.2
      ⟨⟨(U₁, W₁), t.2.2.2, hW₁⟩,
        ⟨(⟨(f, g), ⟨hf, hg⟩⟩, ⟨v, mem_cyclicSubspace_self (g.comp f) v⟩),
          ⟨t.2.1, cyclicSubspace_restrict_top_me f g v hf hg, hbij⟩⟩⟩
    invFun := fun s ↦
      let U₁ := s.1.1.1
      let W₁ := s.1.1.2
      let f := s.2.1.1.1.1
      let g := s.2.1.1.1.2
      let hf := s.2.1.1.2.1
      let hg := s.2.1.1.2.2
      let u₁ := s.2.1.2
      have hU₁ : cyclicSubspace (g.comp f) (u₁ : V) = U₁ :=
        cyclicSubspace_eq_of_restrict_top_me f g U₁ W₁ hf hg u₁ s.2.2.2.1
      have htopW : cyclicSubspace
          ((restrictLinearMap f U₁ W₁ hf).comp (restrictLinearMap g W₁ U₁ hg))
          (restrictLinearMap f U₁ W₁ hf u₁) = ⊤ :=
        cyclicSubspace_image_top_of_bijective s.2.2.2.1 s.2.2.2.2
      have hW₁ : cyclicSubspace (f.comp g) (f (u₁ : V)) = W₁ := by
        have hW₁' := cyclicSubspace_eq_of_restrict_top_me g f W₁ U₁ hg hf
          (restrictLinearMap f U₁ W₁ hf u₁) htopW
        rwa [coe_restrictLinearMap_apply] at hW₁'
      have hbal : IsBalanced f g (u₁ : V) := by
        rw [isBalanced_def, hU₁, hW₁]
        exact s.1.2.1.trans s.1.2.2.symm
      ⟨(f, g, (u₁ : V)), ⟨s.2.2.1, hbal, by rw [hU₁]; exact s.1.2.1⟩⟩
    left_inv := fun _ ↦ Subtype.ext rfl
    right_inv := fun ⟨⟨⟨U₁, W₁⟩, hdimU, hdimW⟩,
        ⟨⟨⟨⟨f, g⟩, ⟨hf, hg⟩⟩, u₁⟩, ⟨hnil, htop, hbij⟩⟩⟩ ↦ by
      have hU₁ : cyclicSubspace (g.comp f) (u₁ : V) = U₁ :=
        cyclicSubspace_eq_of_restrict_top_me f g U₁ W₁ hf hg u₁ htop
      have htopW : cyclicSubspace
          ((restrictLinearMap f U₁ W₁ hf).comp (restrictLinearMap g W₁ U₁ hg))
          (restrictLinearMap f U₁ W₁ hf u₁) = ⊤ :=
        cyclicSubspace_image_top_of_bijective htop hbij
      have hW₁ : cyclicSubspace (f.comp g) (f (u₁ : V)) = W₁ := by
        have hW₁' := cyclicSubspace_eq_of_restrict_top_me g f W₁ U₁ hg hf
          (restrictLinearMap f U₁ W₁ hf u₁) htopW
        rwa [coe_restrictLinearMap_apply] at hW₁'
      have hUW : (⟨(cyclicSubspace (g.comp f) (u₁ : V), cyclicSubspace (f.comp g) (f (u₁ : V))),
          by rw [hU₁]; exact hdimU, by rw [hW₁]; exact hdimW⟩ : S) =
          ⟨(U₁, W₁), hdimU, hdimW⟩ :=
        Subtype.ext (Prod.ext hU₁ hW₁)
      have hcast : ∀ (UW₀ : S) (h : UW₀ = ⟨(U₁, W₁), hdimU, hdimW⟩)
          (q : BalancedSubspaceFiber UW₀.1.1 UW₀.1.2),
          q.1.1.1 = (f, g) → (q.1.2 : V) = (u₁ : V) →
          (⟨UW₀, q⟩ : (UW : S) × BalancedSubspaceFiber UW.1.1 UW.1.2) =
            ⟨⟨(U₁, W₁), hdimU, hdimW⟩,
              ⟨(⟨(f, g), ⟨hf, hg⟩⟩, u₁), ⟨hnil, htop, hbij⟩⟩⟩ := by
        rintro UW₀ rfl ⟨⟨⟨fg', hfg'⟩, u₀⟩, hq⟩ rfl hu₀
        exact Sigma.ext rfl (heq_of_eq (Subtype.ext (Prod.ext rfl (Subtype.ext hu₀))))
      exact hcast _ hUW _ rfl rfl }

private lemma natCard_balancedSubspaceFiber_eq {K V W : Type*} [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    {U₁ : Submodule K V} {W₁ : Submodule K W} {ℓ : ℕ}
    (hU₁ : Module.finrank K U₁ = ℓ) (hW₁ : Module.finrank K W₁ = ℓ) :
    (Nat.card (BalancedSubspaceFiber U₁ W₁) : ℚ) =
      (Matrix.cardGL (Fintype.card K) ℓ : ℚ) ^ 2 *
        (Fintype.card K : ℚ) ^ (ℓ * (Module.finrank K W - ℓ) + ℓ * (Module.finrank K V - ℓ)) *
        ((Fintype.card K : ℚ) ^
            (2 * ((Module.finrank K V - ℓ : ℕ) : ℤ) * (Module.finrank K W - ℓ : ℕ) -
              (Module.finrank K V - ℓ : ℕ) - (Module.finrank K W - ℓ : ℕ)) *
          ((Fintype.card K : ℚ) ^ (Module.finrank K V - ℓ) +
            (Fintype.card K : ℚ) ^ (Module.finrank K W - ℓ) - 1)) := by
  classical
  have hleV : ℓ ≤ Module.finrank K V := hU₁ ▸ Submodule.finrank_le U₁
  have hleW : ℓ ≤ Module.finrank K W := hW₁ ▸ Submodule.finrank_le W₁
  obtain ⟨U₂, hV⟩ := Submodule.exists_isCompl U₁
  obtain ⟨W₂, hW⟩ := Submodule.exists_isCompl W₁
  have hdimU₂ : Module.finrank K U₂ = Module.finrank K V - ℓ := by
    have hadd := Submodule.finrank_add_eq_of_isCompl hV
    omega
  have hdimW₂ : Module.finrank K W₂ = Module.finrank K W - ℓ := by
    have hadd := Submodule.finrank_add_eq_of_isCompl hW
    omega
  have eFiber : BalancedSubspaceFiber U₁ W₁ ≃
      ((U₁ ≃ₗ[K] W₁) × (W₁ ≃ₗ[K] U₁)) ×
        ((U₂ →ₗ[K] W₁) × (W₂ →ₗ[K] U₁) × NilpotentPair K U₂ W₂) :=
    (balancedTripleStep2Equiv hV hW).trans
      (Equiv.prodCongr (cyclicBalancedCoreEquivLinearEquivPair (hU₁.trans hW₁.symm))
        (Equiv.refl _))
  have eIso : ((U₁ ≃ₗ[K] W₁) × (W₁ ≃ₗ[K] U₁)) ≃
      ((Fin ℓ → K) ≃ₗ[K] (Fin ℓ → K)) × ((Fin ℓ → K) ≃ₗ[K] (Fin ℓ → K)) := by
    let eU : U₁ ≃ₗ[K] (Fin ℓ → K) :=
      ((Module.finBasis K U₁).reindex (finCongr hU₁)).equivFun
    let eW : W₁ ≃ₗ[K] (Fin ℓ → K) :=
      ((Module.finBasis K W₁).reindex (finCongr hW₁)).equivFun
    exact Equiv.prodCongr
      { toFun := fun S ↦ eU.symm.trans (S.trans eW)
        invFun := fun T ↦ eU.trans (T.trans eW.symm)
        left_inv := fun S ↦ by ext x; simp
        right_inv := fun T ↦ by ext x; simp }
      { toFun := fun S ↦ eW.symm.trans (S.trans eU)
        invFun := fun T ↦ eW.trans (T.trans eU.symm)
        left_inv := fun S ↦ by ext x; simp
        right_inv := fun T ↦ by ext x; simp }
  have eGL : ((Fin ℓ → K) ≃ₗ[K] (Fin ℓ → K)) ≃ GL (Fin ℓ) K :=
    (LinearMap.GeneralLinearGroup.generalLinearEquiv K (Fin ℓ → K)).symm.toEquiv.trans
      (Matrix.GeneralLinearGroup.toLin : GL (Fin ℓ) K ≃*
        LinearMap.GeneralLinearGroup K (Fin ℓ → K)).symm.toEquiv
  have hcardGL : Nat.card ((Fin ℓ → K) ≃ₗ[K] (Fin ℓ → K)) =
      Matrix.cardGL (Fintype.card K) ℓ := by
    rw [Nat.card_congr eGL, Matrix.natCard_GL_eq_cardGL]
  have hcardIso : (Nat.card ((U₁ ≃ₗ[K] W₁) × (W₁ ≃ₗ[K] U₁)) : ℚ) =
      (Matrix.cardGL (Fintype.card K) ℓ : ℚ) ^ 2 := by
    rw [Nat.card_congr eIso, Nat.card_prod, hcardGL, ← pow_two, Nat.cast_pow]
  have hcardOff : (Nat.card ((U₂ →ₗ[K] W₁) × (W₂ →ₗ[K] U₁)) : ℚ) =
      (Fintype.card K : ℚ) ^ (ℓ * (Module.finrank K W - ℓ) + ℓ * (Module.finrank K V - ℓ)) := by
    rw [Nat.card_prod, natCard_linearMap_eq_pow_lt, natCard_linearMap_eq_pow_lt,
      hdimU₂, hdimW₂, hU₁, hW₁, ← pow_add, Nat.cast_pow,
      mul_comm (Module.finrank K V - ℓ) ℓ, mul_comm (Module.finrank K W - ℓ) ℓ,
      add_comm (ℓ * (Module.finrank K V - ℓ)) (ℓ * (Module.finrank K W - ℓ))]
  have eAssoc := Nat.card_congr (Equiv.prodAssoc (U₂ →ₗ[K] W₁) (W₂ →ₗ[K] U₁)
    (NilpotentPair K U₂ W₂))
  rw [Nat.card_congr eFiber, Nat.card_prod, Nat.cast_mul, hcardIso, ← eAssoc, Nat.card_prod,
    Nat.cast_mul, hcardOff, natCard_nilpotentPair_cast_rat_eq, hdimU₂, hdimW₂]
  ring

/-- Rational count of length-$\ell$ balanced triples: over any finite field
$K$ of cardinality $q = |K|$ and finite-dimensional spaces $V, W$ of dimensions $m, n$,
for every length $\ell \in \mathbb{N}$ the number of triples $(f, g, v)$ with
$(f, g) \in \mathcal{N}(V, W)$, $v \in V$ balanced, and $\dim_K (g \circ f)[v] = \ell$ is
$$q^{2mn + \ell - (m + n)(\ell + 1)} (q^m + q^n - q^\ell)
  \prod_{i=0}^{\ell-1} (q^m - q^i) \prod_{j=0}^{\ell-1} (q^n - q^j).$$ -/
theorem natCard_balancedTripleOfLength_rat_eq (K V W : Type*) [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] (ℓ : ℕ) :
    (Nat.card (BalancedTripleOfLength K V W ℓ) : ℚ) =
      (Fintype.card K : ℚ) ^ (2 * (Module.finrank K V : ℤ) * Module.finrank K W + ℓ -
          ((Module.finrank K V : ℤ) + Module.finrank K W) * (ℓ + 1)) *
        ((Fintype.card K : ℚ) ^ Module.finrank K V +
          (Fintype.card K : ℚ) ^ Module.finrank K W - (Fintype.card K : ℚ) ^ ℓ) *
        (∏ i ∈ Finset.range ℓ,
          ((Fintype.card K : ℚ) ^ Module.finrank K V - (Fintype.card K : ℚ) ^ i)) *
        (∏ j ∈ Finset.range ℓ,
          ((Fintype.card K : ℚ) ^ Module.finrank K W - (Fintype.card K : ℚ) ^ j)) := by
  classical
  let q : ℚ := Fintype.card K
  have hq : q ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let m := Module.finrank K V
  let n := Module.finrank K W
  by_cases hlt : m < ℓ ∨ n < ℓ
  · have hisEmpty : IsEmpty (BalancedTripleOfLength K V W ℓ) := ⟨fun t ↦ by
      have hdimV : Module.finrank K (cyclicSubspace (t.1.2.1.comp t.1.1) t.1.2.2) ≤
          Module.finrank K V := Submodule.finrank_le _
      have hdimW : Module.finrank K (cyclicSubspace (t.1.1.comp t.1.2.1) (t.1.1 t.1.2.2)) ≤
          Module.finrank K W := Submodule.finrank_le _
      have hbal : Module.finrank K (cyclicSubspace (t.1.1.comp t.1.2.1) (t.1.1 t.1.2.2)) = ℓ := by
        rw [← (isBalanced_def _ _ _).mp t.2.2.1]
        exact t.2.2.2
      rw [t.2.2.2] at hdimV
      rw [hbal] at hdimW
      rcases hlt with h1 | h2 <;> omega⟩
    rw [Nat.card_of_isEmpty, Nat.cast_zero, eq_comm]
    rcases hlt with h1 | h2
    · have hp0 : (∏ i ∈ Finset.range ℓ, (q ^ m - q ^ i)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_range.mpr h1) (sub_self _)
      change _ * _ * (∏ i ∈ Finset.range ℓ, (q ^ m - q ^ i)) * _ = 0
      rw [hp0, mul_zero, zero_mul]
    · have hp0 : (∏ j ∈ Finset.range ℓ, (q ^ n - q ^ j)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_range.mpr h2) (sub_self _)
      change _ * _ * _ * (∏ j ∈ Finset.range ℓ, (q ^ n - q ^ j)) = 0
      rw [hp0, mul_zero]
  · push Not at hlt
    have : Finite (V →ₗ[K] W) := Module.finite_of_finite K
    have : Finite (W →ₗ[K] V) := Module.finite_of_finite K
    have : Finite V := Module.finite_of_finite K
    have : Finite W := Module.finite_of_finite K
    have : Finite (Submodule K V) := Finite.of_injective (fun U : Submodule K V ↦ (U : Set V))
      SetLike.coe_injective
    have : Finite (Submodule K W) := Finite.of_injective (fun U : Submodule K W ↦ (U : Set W))
      SetLike.coe_injective
    let S := {p : Submodule K V × Submodule K W //
      Module.finrank K p.1 = ℓ ∧ Module.finrank K p.2 = ℓ}
    let eS : S ≃
        {U : Submodule K V // Module.finrank K U = ℓ} ×
          {W₀ : Submodule K W // Module.finrank K W₀ = ℓ} :=
      { toFun := fun p ↦ (⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2⟩)
        invFun := fun q ↦ ⟨(q.1.1, q.2.1), q.1.2, q.2.2⟩
        left_inv := fun ⟨⟨_, _⟩, _, _⟩ ↦ rfl
        right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
    cases nonempty_fintype S
    have hsigma := Nat.card_congr (balancedTripleOfLengthEquivSigma (K := K) (V := V) (W := W) ℓ)
    rw [Nat.card_sigma] at hsigma
    let c : ℚ :=
      (Matrix.cardGL (Fintype.card K) ℓ : ℚ) ^ 2 *
        q ^ (ℓ * (n - ℓ) + ℓ * (m - ℓ)) *
        (q ^ (2 * ((m - ℓ : ℕ) : ℤ) * (n - ℓ : ℕ) - (m - ℓ : ℕ) - (n - ℓ : ℕ)) *
          (q ^ (m - ℓ) + q ^ (n - ℓ) - 1))
    have hconst : (Nat.card (BalancedTripleOfLength K V W ℓ) : ℚ) = (Nat.card S : ℚ) * c := by
      rw [hsigma, Nat.cast_sum]
      calc ∑ uw : S, (Nat.card (BalancedSubspaceFiber uw.1.1 uw.1.2) : ℚ)
          = ∑ _uw : S, c := Finset.sum_congr rfl fun uw _ ↦
              natCard_balancedSubspaceFiber_eq uw.2.1 uw.2.2
        _ = (Nat.card S : ℚ) * c := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
    have hS_card : (Nat.card S : ℚ) =
        ((qBinom (Fintype.card K) m ℓ : ℕ) : ℚ) * ((qBinom (Fintype.card K) n ℓ : ℕ) : ℚ) := by
      rw [Nat.card_congr eS, Nat.card_prod, Nat.cast_mul,
        natCard_subspace_finrank_eq_qBinom, natCard_subspace_finrank_eq_qBinom]
    have hqprod : ∀ k : ℕ, ℓ ≤ k →
        ((qBinom (Fintype.card K) k ℓ * Matrix.cardGL (Fintype.card K) ℓ : ℕ) : ℚ) =
          ∏ i ∈ Finset.range ℓ, (q ^ k - q ^ i) := fun k hk ↦ by
      rw [Matrix.qBinom_mul_cardGL, Nat.cast_prod]
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hik : i ≤ k := (Finset.mem_range.mp hi).le.trans hk
      have hpow_le : Fintype.card K ^ i ≤ Fintype.card K ^ k :=
        Nat.pow_le_pow_right Fintype.card_pos hik
      rw [Nat.cast_sub hpow_le, Nat.cast_pow, Nat.cast_pow]
    have hprod_m : ((qBinom (Fintype.card K) m ℓ : ℕ) : ℚ) *
        (Matrix.cardGL (Fintype.card K) ℓ : ℚ) =
        ∏ i ∈ Finset.range ℓ, (q ^ m - q ^ i) := by
      rw [← Nat.cast_mul]
      exact hqprod m hlt.1
    have hprod_n : ((qBinom (Fintype.card K) n ℓ : ℕ) : ℚ) *
        (Matrix.cardGL (Fintype.card K) ℓ : ℚ) =
        ∏ j ∈ Finset.range ℓ, (q ^ n - q ^ j) := by
      rw [← Nat.cast_mul]
      exact hqprod n hlt.2
    have hfactor : q ^ ℓ * (q ^ (m - ℓ) + q ^ (n - ℓ) - 1) = q ^ m + q ^ n - q ^ ℓ := by
      rw [mul_sub, mul_add, mul_one, ← pow_add, ← pow_add,
        Nat.add_sub_of_le hlt.1, Nat.add_sub_of_le hlt.2]
    have hexp :
        ((ℓ * (n - ℓ) + ℓ * (m - ℓ) : ℕ) : ℤ) +
          (2 * ((m - ℓ : ℕ) : ℤ) * (n - ℓ : ℕ) - (m - ℓ : ℕ) - (n - ℓ : ℕ)) - ℓ =
          2 * (m : ℤ) * n + ℓ - ((m : ℤ) + n) * (ℓ + 1) := by
      have h1 : ((m - ℓ : ℕ) : ℤ) = (m : ℤ) - ℓ := Nat.cast_sub hlt.1
      have h2 : ((n - ℓ : ℕ) : ℤ) = (n : ℤ) - ℓ := Nat.cast_sub hlt.2
      have hmul_sub1 : ((ℓ * (n - ℓ) : ℕ) : ℤ) = (ℓ : ℤ) * ((n : ℤ) - ℓ) := by
        rw [Nat.cast_mul, h2]
      have hmul_sub2 : ((ℓ * (m - ℓ) : ℕ) : ℤ) = (ℓ : ℤ) * ((m : ℤ) - ℓ) := by
        rw [Nat.cast_mul, h1]
      rw [Nat.cast_add, hmul_sub1, hmul_sub2, h1, h2]
      ring
    have hzpow_eq : q ^ (ℓ * (n - ℓ) + ℓ * (m - ℓ)) *
        q ^ (2 * ((m - ℓ : ℕ) : ℤ) * (n - ℓ : ℕ) - (m - ℓ : ℕ) - (n - ℓ : ℕ)) *
          (q ^ (m - ℓ) + q ^ (n - ℓ) - 1) =
        q ^ (2 * (m : ℤ) * n + ℓ - ((m : ℤ) + n) * (ℓ + 1)) * (q ^ m + q ^ n - q ^ ℓ) := by
      have hpow_split :
          q ^ (ℓ * (n - ℓ) + ℓ * (m - ℓ)) *
            q ^ (2 * ((m - ℓ : ℕ) : ℤ) * (n - ℓ : ℕ) - (m - ℓ : ℕ) - (n - ℓ : ℕ)) =
          q ^ (2 * (m : ℤ) * n + ℓ - ((m : ℤ) + n) * (ℓ + 1)) * q ^ ℓ := by
        rw [← zpow_natCast q (ℓ * (n - ℓ) + ℓ * (m - ℓ)), ← zpow_natCast q ℓ, ← zpow_add₀ hq,
          ← zpow_add₀ hq]
        congr 1
        linarith
      rw [hpow_split, mul_assoc, hfactor]
    rw [hconst, hS_card]
    dsimp only [c]
    calc
      ((qBinom (Fintype.card K) m ℓ : ℕ) : ℚ) * ((qBinom (Fintype.card K) n ℓ : ℕ) : ℚ) *
          ((Matrix.cardGL (Fintype.card K) ℓ : ℚ) ^ 2 * q ^ (ℓ * (n - ℓ) + ℓ * (m - ℓ)) *
            (q ^ (2 * ((m - ℓ : ℕ) : ℤ) * (n - ℓ : ℕ) - (m - ℓ : ℕ) - (n - ℓ : ℕ)) *
              (q ^ (m - ℓ) + q ^ (n - ℓ) - 1)))
          = (q ^ (ℓ * (n - ℓ) + ℓ * (m - ℓ)) *
              q ^ (2 * ((m - ℓ : ℕ) : ℤ) * (n - ℓ : ℕ) - (m - ℓ : ℕ) - (n - ℓ : ℕ)) *
              (q ^ (m - ℓ) + q ^ (n - ℓ) - 1)) *
            (((qBinom (Fintype.card K) m ℓ : ℕ) : ℚ) * (Matrix.cardGL (Fintype.card K) ℓ : ℚ)) *
            (((qBinom (Fintype.card K) n ℓ : ℕ) : ℚ) * (Matrix.cardGL (Fintype.card K) ℓ : ℚ)) := by
          ring
      _ = q ^ (2 * (m : ℤ) * n + ℓ - ((m : ℤ) + n) * (ℓ + 1)) * (q ^ m + q ^ n - q ^ ℓ) *
            (∏ i ∈ Finset.range ℓ, (q ^ m - q ^ i)) *
            (∏ j ∈ Finset.range ℓ, (q ^ n - q ^ j)) := by
          rw [hzpow_eq, hprod_m, hprod_n]

/-- $q$-binomial form of `natCard_balancedTripleOfLength_rat_eq`. -/
theorem natCard_balancedTripleOfLength_rat_eq_qBinom (K V W : Type*) [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] (ℓ : ℕ) :
    (Nat.card (BalancedTripleOfLength K V W ℓ) : ℚ) =
      (Fintype.card K : ℚ) ^ (2 * (Module.finrank K V : ℤ) * Module.finrank K W + ℓ -
          ((Module.finrank K V : ℤ) + Module.finrank K W) * (ℓ + 1)) *
        ((Fintype.card K : ℚ) ^ Module.finrank K V +
          (Fintype.card K : ℚ) ^ Module.finrank K W - (Fintype.card K : ℚ) ^ ℓ) *
        (qBinom (Fintype.card K) (Module.finrank K V) ℓ : ℚ) *
        (qBinom (Fintype.card K) (Module.finrank K W) ℓ : ℚ) *
        (Matrix.cardGL (Fintype.card K) ℓ : ℚ) ^ 2 := by
  rw [natCard_balancedTripleOfLength_rat_eq]
  have hqprod : ∀ k : ℕ,
      (∏ i ∈ Finset.range ℓ, ((Fintype.card K : ℚ) ^ k - (Fintype.card K : ℚ) ^ i)) =
        qBinom (Fintype.card K : ℚ) k ℓ * (Matrix.cardGL (Fintype.card K) ℓ : ℚ) := fun k ↦ by
    have hcast : qBinom (Fintype.card K : ℚ) k ℓ =
        ((qBinom (Fintype.card K) k ℓ : ℕ) : ℚ) := by
      simpa using (RingHom.map_qBinom (Nat.castRingHom ℚ) (Fintype.card K) k ℓ).symm
    rw [hcast]
    rcases lt_or_ge k ℓ with hlt | hle
    · rw [qBinom_eq_zero_of_lt _ hlt, Nat.cast_zero, zero_mul]
      exact Finset.prod_eq_zero (Finset.mem_range.mpr hlt) (sub_self _)
    · rw [← Nat.cast_mul, Matrix.qBinom_mul_cardGL, Nat.cast_prod]
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hik : i ≤ k := (Finset.mem_range.mp hi).le.trans hle
      rw [Nat.cast_sub (Nat.pow_le_pow_right Fintype.card_pos hik), Nat.cast_pow, Nat.cast_pow]
  rw [hqprod (Module.finrank K V), hqprod (Module.finrank K W)]
  ring

end LengthLBalancedTriples

/-! ### Concrete Benchmarks on $V = \mathbb{F}_2^2$ and $W = \mathbb{F}_2^3$ -/

section ConcreteBenchmarks

/-- Over $\mathbb{F}_2$ ($q = 2$) with $V = \mathbb{F}_2^2$ ($m = 2$) and $W = \mathbb{F}_2^3$
($n = 3$):
- $|\mathcal{N}(V, W)| = 2^{12 - 2 - 3}(2^2 + 2^3 - 1) = 128 \cdot 11 = 1408$,
- $\mathbb{P}((f, g) \in \mathcal{N}(V, W)) = 11 / 32$,
- $\mathbb{P}(v \text{ is balanced}) = 8 / 11 > 1/2$. -/
theorem concrete_benchmarks_zmod_two_fin_two_fin_three :
    Nat.card (NilpotentPair (ZMod 2) (Fin 2 → ZMod 2) (Fin 3 → ZMod 2)) = 1408 ∧
      probNilpotentPair (ZMod 2) (Fin 2 → ZMod 2) (Fin 3 → ZMod 2) = 11 / 32 ∧
      probBalancedVector (ZMod 2) (Fin 2 → ZMod 2) (Fin 3 → ZMod 2) = 8 / 11 := by
  have h1 : Nat.card (NilpotentPair (ZMod 2) (Fin 2 → ZMod 2) (Fin 3 → ZMod 2)) = 1408 := by
    rw [natCard_nilpotentPair_eq_closed, ZMod.card, Module.finrank_fin_fun, Module.finrank_fin_fun]
    norm_num
  have h2 : probNilpotentPair (ZMod 2) (Fin 2 → ZMod 2) (Fin 3 → ZMod 2) = 11 / 32 := by
    rw [probNilpotentPair_eq_div, ZMod.card, Module.finrank_fin_fun, Module.finrank_fin_fun]
    norm_num
  have h3 : probBalancedVector (ZMod 2) (Fin 2 → ZMod 2) (Fin 3 → ZMod 2) = 8 / 11 := by
    rw [probBalancedVector_eq, ZMod.card, Module.finrank_fin_fun, Module.finrank_fin_fun]
    norm_num
  exact ⟨h1, h2, h3⟩

/-- Concrete length-$\ell$ partition check on $V = \mathbb{F}_2^2$, $W = \mathbb{F}_2^1$ ($q = 2$,
$m = 2$, $n = 1$), where $|\mathrm{Hom}(V, W) \times \mathrm{Hom}(W, V)| = 2^{4} = 16$:
- for $\ell = 0$: $10$ triples (one per nilpotent pair, $v = 0$),
- for $\ell = 1$: $2^{4 + 1 - 3 \cdot 2} (2^2 + 2^1 - 2^1) (2^2 - 1)(2^1 - 1)
  = 2^{-1} \cdot 4 \cdot 3 \cdot 1 = 6$,
- for $\ell = 2$: $0$ triples (since $\dim W = 1 < 2$),
summing to $10 + 6 + 0 = 16 = 2^{2 \cdot 2 \cdot 1}$. -/
theorem concrete_length_counts_zmod_two_fin_two_fin_one :
    (Nat.card (BalancedTripleOfLength (ZMod 2) (Fin 2 → ZMod 2) (Fin 1 → ZMod 2) 0) : ℚ) = 10 ∧
      (Nat.card (BalancedTripleOfLength (ZMod 2) (Fin 2 → ZMod 2) (Fin 1 → ZMod 2) 1) : ℚ) = 6 ∧
      (Nat.card (BalancedTripleOfLength (ZMod 2) (Fin 2 → ZMod 2) (Fin 1 → ZMod 2) 2) : ℚ) = 0 := by
  have h0 : (Nat.card (BalancedTripleOfLength (ZMod 2) (Fin 2 → ZMod 2) (Fin 1 → ZMod 2) 0) : ℚ) =
      10 := by
    rw [natCard_balancedTripleOfLength_rat_eq, ZMod.card, Module.finrank_fin_fun,
      Module.finrank_fin_fun]
    norm_num
  have h1 : (Nat.card (BalancedTripleOfLength (ZMod 2) (Fin 2 → ZMod 2) (Fin 1 → ZMod 2) 1) : ℚ) =
      6 := by
    rw [natCard_balancedTripleOfLength_rat_eq, ZMod.card, Module.finrank_fin_fun,
      Module.finrank_fin_fun]
    norm_num
  have h2 : (Nat.card (BalancedTripleOfLength (ZMod 2) (Fin 2 → ZMod 2) (Fin 1 → ZMod 2) 2) : ℚ) =
      0 := by
    rw [natCard_balancedTripleOfLength_rat_eq, ZMod.card, Module.finrank_fin_fun,
      Module.finrank_fin_fun]
    have hp0 : (∏ j ∈ Finset.range 2, ((2 : ℚ) - (2 : ℚ) ^ j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : 1 < 2)) (by norm_num)
    norm_num [hp0]
  exact ⟨h0, h1, h2⟩

end ConcreteBenchmarks

end Papers.arxiv_2512_03367
