module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tewodros Amdeberhan, Doron Zeilberger,
   "Proofs Of Three Geode Conjectures", arXiv:2506.17862 (v1), https://arxiv.org/abs/2506.17862v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_17862.Defs

/-!
# The Third Geode Conjecture: General Collapse and $2a$-Variate Lagrange Inversion

This module formalizes Theorem 3.1 (`\label{conj3}` in `arXiv:2506.17862` v1) and the $2a$-variate
Lagrange inversion coefficient formulas (`geode.tex:293–308`):
- **Multivariate substitution & countable series collapse** (`conj3`, `conj3_diag`,
  `conj3_geodeSeries`): for every $a \ge 0$, substituting $(-f, f, \dots, -f, f)$ into either the
  finite $2a$-variate Geode series or the full 1-based countable series `geodeSeries R` yields
  $\sum_{n=0}^{\infty} a^n f^n$.
- **$2a$-variate Lagrange inversion coefficient formulas** (`hyperCatalan_twoA_eq_rat`,
  `hyperCatalan_twoA_eq_multinomial_rat`, `hyperCatalan_twoA_signed_eq_multinomial_rat`):
  closed-form binomial–multinomial and alternating-sign evaluations of the $2a$-variate
  Hyper-Catalan numbers (`geode.tex:304–308`).

The Section 3 Wilf–Zeilberger proof for $a = 1$ lives in the sibling module
`Papers.arxiv_2506_17862.ConjectureThreeCaseOne`, the $a > 1$ bounded-partition equivalence and
Claims 1–2 via constant-term extraction live in
`Papers.arxiv_2506_17862.ConjectureThreePartitions`, and the $a > 1$ polynomial-division bridge
lives in `Papers.arxiv_2506_17862.ConjectureThreeBridge`.

## Main declarations

- `Papers.arxiv_2506_17862.alternSign`, `Papers.arxiv_2506_17862.twoAArity`: alternating
  unit weights $(-1)^{i+1}$ and $2a$-variate arity map $i \mapsto i + 2$.
- `Papers.arxiv_2506_17862.conj3`, `Papers.arxiv_2506_17862.conj3_diag`,
  `Papers.arxiv_2506_17862.conj3_geodeSeries`: Theorem 3.1 on finite and
  countable 1-based Geode series.
- `Papers.arxiv_2506_17862.hyperCatalan_twoA_eq_rat`,
  `Papers.arxiv_2506_17862.hyperCatalan_twoA_eq_multinomial_rat`,
  `Papers.arxiv_2506_17862.hyperCatalan_twoA_signed_eq_multinomial_rat`: Lagrange inversion
  formulas for the $2a$-variate Hyper-Catalan coefficient (`geode.tex:304–308`).

## Source correspondence

- `geode.tex` (`arXiv:2506.17862` v1, `\end{document}` at line 466):
  - Theorem 3.1 (`\label{conj3}`, `geode.tex:293–295`): `conj3`, `conj3_diag`, `conj3_geodeSeries`.
  - $2a$-variate Lagrange inversion (`geode.tex:304–308`): `hyperCatalan_twoA_eq_rat`,
    `hyperCatalan_twoA_eq_multinomial_rat`, `hyperCatalan_twoA_signed_eq_multinomial_rat`.
-/

public section

open scoped Finset

namespace Papers.arxiv_2506_17862

/-! ### Alternating sign weights and $2a$-variate geometric collapse -/

/-- Alternating unit vector `alternSign a : Fin (2 * a) → ℤ` taking value `(-1)^(i + 1)` at
0-based index `i` (representing `-1, +1, ..., -1, +1`). -/
@[expose] def alternSign (a : ℕ) (i : Fin (2 * a)) : ℤ :=
  if Even (i : ℕ) then -1 else 1

/-- Unfolding formula for `alternSign`. -/
theorem alternSign_def (a : ℕ) (i : Fin (2 * a)) :
    alternSign a i = if Even (i : ℕ) then -1 else 1 := rfl

@[simp]
theorem alternSign_cast {R : Type*} [Ring R] {a : ℕ} (i : Fin (2 * a)) :
    (alternSign a i : R) = (-1 : R) ^ ((i : ℕ) + 1) := by
  simp only [alternSign]
  by_cases hi : Even (i : ℕ)
  · rw [ite_eq_left hi]
    obtain ⟨k, hk⟩ := hi
    rw [hk, show k + k + 1 = 2 * k + 1 by omega, pow_add, pow_mul]
    simp
  · rw [ite_eq_right hi]
    obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hi
    rw [hk, show 2 * k + 1 + 1 = 2 * (k + 1) by omega, pow_mul]
    simp

/-- Arity map `twoAArity a : Fin (2 * a) → ℕ` sending 0-based index `i` (variable `t_{i+1}`)
to arity `i + 2` (matching $0 = 1 - \alpha + \sum_{k=1}^{2a} t_k \alpha^{k+1}$). -/
@[expose] def twoAArity (a : ℕ) (i : Fin (2 * a)) : ℕ := (i : ℕ) + 2

/-- Unfolding formula for `twoAArity`. -/
theorem twoAArity_def (a : ℕ) (i : Fin (2 * a)) :
    twoAArity a i = (i : ℕ) + 2 := rfl

@[simp]
theorem twoAArity_apply {a : ℕ} (i : Fin (2 * a)) : twoAArity a i = (i : ℕ) + 2 := rfl

private def finTwoMulEquiv (a : ℕ) : Fin (2 * a) ≃ Fin a × Fin 2 where
  toFun i :=
    (⟨(i : ℕ) / 2, (Nat.div_lt_iff_lt_mul (by decide)).mpr (by have hi := i.isLt; omega)⟩,
      ⟨(i : ℕ) % 2, Nat.mod_lt _ (by decide)⟩)
  invFun p :=
    have h1 : (p.1 : ℕ) < a := p.1.isLt
    have h2 : (p.2 : ℕ) < 2 := p.2.isLt
    ⟨2 * (p.1 : ℕ) + (p.2 : ℕ), by omega⟩
  left_inv i := Fin.ext (by dsimp only; omega)
  right_inv p := by
    have h2 : (p.2 : ℕ) < 2 := p.2.isLt
    exact Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega))

private lemma sum_finTwoMul {R : Type*} [AddCommMonoid R] (a : ℕ) (f : Fin (2 * a) → R) :
    ∑ i : Fin (2 * a), f i =
      ∑ k : Fin a,
        (f ⟨2 * (k : ℕ), by have hk := k.isLt; omega⟩ +
          f ⟨2 * (k : ℕ) + 1, by have hk := k.isLt; omega⟩) := by
  let e := finTwoMulEquiv a
  have h1 : ∑ i : Fin (2 * a), f i = ∑ p : Fin a × Fin 2, f (e.symm p) :=
    Fintype.sum_equiv e _ _ fun i ↦ by rw [e.symm_apply_apply]
  rw [h1, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Fin.sum_univ_two]
  rfl

/-- The alternating weights `alternSign a i` sum to `0` over `Fin (2 * a)` in any ring `R`. -/
theorem sum_alternSign_eq_zero {R : Type*} [Ring R] (a : ℕ) :
    ∑ i : Fin (2 * a), (alternSign a i : R) = 0 := by
  rw [sum_finTwoMul a (fun i ↦ (alternSign a i : R))]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have he : Even (2 * (k : ℕ)) := ⟨(k : ℕ), two_mul (k : ℕ)⟩
  have ho : ¬Even (2 * (k : ℕ) + 1) := by intro ⟨r, hr⟩; omega
  simp [alternSign, he, ho]

private lemma sum_twoAArity_mul_alternSign {R : Type*} [Ring R] (a : ℕ) :
    ∑ i : Fin (2 * a), ((twoAArity a i : R) * (alternSign a i : R)) = (a : R) := by
  rw [sum_finTwoMul a (fun i ↦ (twoAArity a i : R) * (alternSign a i : R))]
  have hterm : ∀ k ∈ (Finset.univ : Finset (Fin a)),
      ((twoAArity a ⟨2 * (k : ℕ), by have hk := k.isLt; omega⟩ : R) *
          (alternSign a ⟨2 * (k : ℕ), by have hk := k.isLt; omega⟩ : R)) +
        ((twoAArity a ⟨2 * (k : ℕ) + 1, by have hk := k.isLt; omega⟩ : R) *
          (alternSign a ⟨2 * (k : ℕ) + 1, by have hk := k.isLt; omega⟩ : R)) = (1 : R) :=
    fun k _ ↦ by
      have he : Even (2 * (k : ℕ)) := ⟨(k : ℕ), two_mul (k : ℕ)⟩
      have ho : ¬Even (2 * (k : ℕ) + 1) := by intro ⟨r, hr⟩; omega
      simp only [twoAArity, alternSign, he, ho, ↓reduceIte, Nat.cast_add, Nat.cast_mul,
        Nat.cast_one, Nat.cast_ofNat, Int.cast_neg, Int.cast_one]
      have hcomm : ∀ x : R, (x + 2) * (-1) + (x + 1 + 2) * 1 = 1 := fun x ↦ by
        rw [mul_neg, mul_one, mul_one]
        calc
          -(x + 2) + (x + 1 + 2) = -x - 2 + x + 1 + 2 := by abel
          _ = 1 := by abel
      exact hcomm _
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]

/-- Alternating $2a$-variate Geode substitution identity: for any `a : ℕ`, commutative rings
`R` and `S` with `[Algebra R S]`, and any multivariate power series `f : MvPowerSeries τ S` with
`constantCoeff f = 0`, substituting $t_1 = -f, t_2 = f, \dots, t_{2a-1} = -f, t_{2a} = f$ into
the $2a$-variate Geode series gives $\sum_{n=0}^{\infty} a^n f^n$. -/
theorem conj3 {R : Type*} [CommRing R] {τ S : Type*} [CommRing S] [Algebra R S] (a : ℕ)
    {f : MvPowerSeries τ S} (hf : MvPowerSeries.constantCoeff f = 0) :
    MvPowerSeries.subst (fun i : Fin (2 * a) ↦ (alternSign a i : S) • f)
        (MvPowerSeries.geodeSeries (twoAArity a) R) =
      PowerSeries.subst f (PowerSeries.mk fun n ↦ (a : S) ^ n) := by
  have h := MvPowerSeries.subst_geodeSeries_eq_geom (R := R) (twoAArity a)
    (fun i ↦ (alternSign a i : S)) (sum_alternSign_eq_zero (R := S) a) hf
  rw [sum_twoAArity_mul_alternSign (R := S) a] at h
  exact h

/-- Univariate diagonal form of the alternating $2a$-variate Geode identity: under
$t_k \mapsto (-1)^k X$, `diagPowerSeries (rescale ... geodeSeries)` equals $\sum_{n \ge 0} a^n X^n$
over any commutative ring `R`. -/
theorem conj3_diag (R : Type*) [CommRing R] (a : ℕ) :
    MvPowerSeries.diagPowerSeries
        (MvPowerSeries.rescale (fun i : Fin (2 * a) ↦ (alternSign a i : R))
          (MvPowerSeries.geodeSeries (twoAArity a) R)) =
      PowerSeries.mk fun n ↦ (a : R) ^ n := by
  have h := MvPowerSeries.diagPowerSeries_rescale_geodeSeries_eq_geom (R := R) (twoAArity a)
    (fun i ↦ (alternSign a i : R)) (sum_alternSign_eq_zero (R := R) a)
  rw [sum_twoAArity_mul_alternSign (R := R) a] at h
  exact h

private lemma subst_eq_subst_restrictSeries {τ R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (s : Finset ℕ+) {g : ℕ+ → MvPowerSeries τ S}
    (hg0 : ∀ k, MvPowerSeries.constantCoeff (g k) = 0)
    (hgsupp : ∀ k, k ∉ s → g k = 0)
    (F : MvPowerSeries ℕ+ R) :
    MvPowerSeries.subst g F =
      MvPowerSeries.subst (fun i : s ↦ g i.1) (MvPowerSeries.restrictSeries s F) := by
  classical
  have ha : MvPowerSeries.HasSubst g :=
    ⟨fun k ↦ by rw [hg0]; exact IsNilpotent.zero, fun d ↦
      s.finite_toSet.subset fun k hk ↦ by
        by_contra hns
        simp [hgsupp k hns] at hk⟩
  have ha' : MvPowerSeries.HasSubst (fun i : s ↦ g i.1) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦ hg0 i.1
  ext e
  rw [MvPowerSeries.coeff_subst ha, MvPowerSeries.coeff_subst ha']
  let H : (ℕ+ →₀ ℕ) → S := fun d ↦
    MvPowerSeries.coeff d F • MvPowerSeries.coeff e (d.prod fun k m ↦ g k ^ m)
  let emb : (s →₀ ℕ) → (ℕ+ →₀ ℕ) := Finsupp.embDomain (MvPowerSeries.embSub s)
  have hzero : ∀ d : ℕ+ →₀ ℕ, d ∉ Set.range emb → H d = 0 := by
    intro d hd
    have hnsub : ¬ (d.support ⊆ s) := fun hsub ↦
      hd ⟨d.subtypeDomain (· ∈ s), MvPowerSeries.embSub_subtypeDomain hsub⟩
    obtain ⟨k, hk_supp, hk_ns⟩ := Finset.not_subset.mp hnsub
    have hdk : d k ≠ 0 := Finsupp.mem_support_iff.mp hk_supp
    have hprod0 : (d.prod fun k m ↦ g k ^ m) = 0 := by
      rw [Finsupp.prod]
      exact Finset.prod_eq_zero hk_supp (by rw [hgsupp k hk_ns, zero_pow hdk])
    simp [H, hprod0]
  let eEquiv : (s →₀ ℕ) ≃ Set.range emb :=
    Equiv.ofInjective emb (Finsupp.embDomain_injective (MvPowerSeries.embSub s))
  have hcomp : (∑ᶠ x : Set.range emb, H x.1) = ∑ᶠ u : s →₀ ℕ, H (emb u) :=
    (finsum_comp_equiv eEquiv).symm
  calc
    ∑ᶠ d : ℕ+ →₀ ℕ, H d
      = ∑ᶠ d : ℕ+ →₀ ℕ, ∑ᶠ (_ : d ∈ Set.range emb), H d := by
          refine finsum_congr fun d ↦ ?_
          by_cases hd : d ∈ Set.range emb
          · simp [hd]
          · simp [hd, hzero d hd]
    _ = ∑ᶠ x : Set.range emb, H x.1 := (finsum_subtype_eq_finsum_cond (· ∈ Set.range emb)).symm
    _ = ∑ᶠ u : s →₀ ℕ, H (emb u) := hcomp
    _ = ∑ᶠ u : s →₀ ℕ,
          MvPowerSeries.coeff u (MvPowerSeries.restrictSeries s F) •
            MvPowerSeries.coeff e (u.prod fun i m ↦ g i.1 ^ m) := by
          refine finsum_congr fun u ↦ ?_
          dsimp only [H, emb]
          rw [← MvPowerSeries.coeff_restrictSeries s F u, Finsupp.prod_embDomain]
          rfl

private lemma embDomain_equiv_surjective {σ τ : Type*} (e : σ ≃ τ) :
    Function.Surjective (Finsupp.embDomain e.toEmbedding : (σ →₀ ℕ) → (τ →₀ ℕ)) := by
  intro d
  refine ⟨Finsupp.equivMapDomain e.symm d, ?_⟩
  ext y
  have hex : ∃ a : σ, e.toEmbedding a = y := ⟨e.symm y, e.apply_symm_apply y⟩
  rw [Finsupp.embDomain_apply, dite_eq_left hex, Finsupp.equivMapDomain_apply, e.symm_symm]
  congr 1
  exact hex.choose_spec

private lemma renameEquiv_geodeSeries {σ τ : Type*} [Finite σ] [Finite τ] [Nonempty τ]
    (R : Type*) [CommSemiring R] (e : σ ≃ τ) (p : σ → ℕ) (q : τ → ℕ)
    (hpq : ∀ i : σ, q (e i) = p i) :
    MvPowerSeries.renameEquiv R e (MvPowerSeries.geodeSeries p R) =
      MvPowerSeries.geodeSeries q R := by
  classical
  let _ := Fintype.ofFinite σ
  let _ := Fintype.ofFinite τ
  have hnat :
      MvPowerSeries.renameEquiv ℕ e (MvPowerSeries.geodeSeries p ℕ) =
        MvPowerSeries.geodeSeries q ℕ := by
    refine MvPowerSeries.geodeSeries_unique q ?_
    have hhc :
        MvPowerSeries.renameEquiv ℕ e (MvPowerSeries.hyperCatalanSeries p ℕ) =
          MvPowerSeries.hyperCatalanSeries q ℕ := by
      rw [MvPowerSeries.eq_hyperCatalanSeries_of_finite_iff]
      have h0 := congrArg (MvPowerSeries.renameEquiv ℕ e)
        (MvPowerSeries.hyperCatalanSeries_eq_of_finite (R := ℕ) p)
      rw [map_add, map_one, map_sum] at h0
      nth_rw 1 [h0]
      congr 1
      refine Fintype.sum_equiv e _ _ fun i ↦ ?_
      rw [map_mul, map_pow]
      change MvPowerSeries.rename e (MvPowerSeries.X i) * _ = _
      rw [MvPowerSeries.rename_X, hpq i]
    have h1 := congrArg (MvPowerSeries.renameEquiv ℕ e)
      (MvPowerSeries.hyperCatalanSeries_eq_one_add_linearVarSum_mul_geodeSeries (R := ℕ) p)
    rw [map_add, map_one, map_mul, hhc] at h1
    have hlvs :
        MvPowerSeries.renameEquiv ℕ e (MvPowerSeries.linearVarSum σ ℕ) =
          MvPowerSeries.linearVarSum τ ℕ := by
      rw [MvPowerSeries.linearVarSum_eq_sum, MvPowerSeries.linearVarSum_eq_sum, map_sum]
      refine Fintype.sum_equiv e _ _ fun i ↦ ?_
      change MvPowerSeries.rename e (MvPowerSeries.X i) = MvPowerSeries.X (e i)
      exact MvPowerSeries.rename_X e i
    rw [hlvs] at h1
    exact h1
  ext d
  obtain ⟨u, rfl⟩ := embDomain_equiv_surjective e d
  have hnat_u := congrArg (MvPowerSeries.coeff (Finsupp.embDomain e.toEmbedding u)) hnat
  change MvPowerSeries.coeff (Finsupp.embDomain e.toEmbedding u)
      (MvPowerSeries.rename e.toEmbedding (MvPowerSeries.geodeSeries p ℕ)) =
    MvPowerSeries.coeff (Finsupp.embDomain e.toEmbedding u)
      (MvPowerSeries.geodeSeries q ℕ) at hnat_u
  rw [MvPowerSeries.coeff_embDomain_rename e.toEmbedding, MvPowerSeries.coeff_geodeSeries,
    MvPowerSeries.coeff_geodeSeries] at hnat_u
  change MvPowerSeries.coeff (Finsupp.embDomain e.toEmbedding u)
      (MvPowerSeries.rename e.toEmbedding (MvPowerSeries.geodeSeries p R)) =
    MvPowerSeries.coeff (Finsupp.embDomain e.toEmbedding u) (MvPowerSeries.geodeSeries q R)
  rw [MvPowerSeries.coeff_embDomain_rename e.toEmbedding, MvPowerSeries.coeff_geodeSeries,
    MvPowerSeries.coeff_geodeSeries]
  exact congrArg Nat.cast hnat_u

private lemma subst_renameEquiv {σ τ υ R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (e : σ ≃ τ) {b : τ → MvPowerSeries υ S} (hb : MvPowerSeries.HasSubst b)
    (F : MvPowerSeries σ R) :
    MvPowerSeries.subst b (MvPowerSeries.renameEquiv R e F) =
      MvPowerSeries.subst (b ∘ e) F := by
  have hb' : MvPowerSeries.HasSubst (b ∘ e) :=
    ⟨fun i ↦ hb.const_coeff (e i), fun d ↦
      (hb.coeff_zero d).preimage e.injective.injOn⟩
  let embEquiv : (σ →₀ ℕ) ≃ (τ →₀ ℕ) :=
    Equiv.ofBijective (Finsupp.embDomain e.toEmbedding)
      ⟨Finsupp.embDomain_injective e.toEmbedding, embDomain_equiv_surjective e⟩
  ext u
  rw [MvPowerSeries.coeff_subst hb, MvPowerSeries.coeff_subst hb', ← finsum_comp_equiv embEquiv]
  refine finsum_congr fun d ↦ ?_
  change MvPowerSeries.coeff (Finsupp.embDomain e.toEmbedding d)
      (MvPowerSeries.rename e.toEmbedding F) •
      MvPowerSeries.coeff u ((Finsupp.embDomain e.toEmbedding d).prod fun i m ↦ b i ^ m) = _
  rw [MvPowerSeries.coeff_embDomain_rename e.toEmbedding, Finsupp.prod_embDomain]
  rfl

/-- Theorem 3.1 directly on the full countable 1-based Geode series
`Papers.arxiv_2506_17862.geodeSeries R : MvPowerSeries ℕ+ R`: substituting
$t_k = (-1)^k f$ for $1 \le k \le 2a$ and $t_k = 0$ for $k > 2a$ yields
$\sum_{n=0}^{\infty} a^n f^n$. -/
theorem conj3_geodeSeries {R : Type*} [CommRing R] {τ S : Type*} [CommRing S] [Algebra R S]
    (a : ℕ) {f : MvPowerSeries τ S} (hf : MvPowerSeries.constantCoeff f = 0) :
    MvPowerSeries.subst
        (fun k : ℕ+ ↦ if (k : ℕ) ≤ 2 * a then ((-1 : S) ^ (k : ℕ)) • f else 0)
        (geodeSeries R) =
      PowerSeries.subst f (PowerSeries.mk fun n ↦ (a : S) ^ n) := by
  classical
  let g : ℕ+ → MvPowerSeries τ S :=
    fun k ↦ if (k : ℕ) ≤ 2 * a then ((-1 : S) ^ (k : ℕ)) • f else 0
  have hg0 : ∀ k, MvPowerSeries.constantCoeff (g k) = 0 := by
    intro k
    by_cases hk : (k : ℕ) ≤ 2 * a
    · simp [g, hk, hf]
    · simp [g, hk]
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · have hgsupp : ∀ k : ℕ+, k ∉ (∅ : Finset ℕ+) → g k = 0 := fun k _ ↦ by
      have hk : ¬ ((k : ℕ) ≤ 2 * 0) := by have := k.pos; omega
      dsimp only [g]
      rw [ite_eq_right hk]
    rw [subst_eq_subst_restrictSeries (∅ : Finset ℕ+) hg0 hgsupp]
    have ha0 : MvPowerSeries.HasSubst (fun i : (∅ : Finset ℕ+) ↦ g i.1) :=
      MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦ hg0 i.1
    have hsf : PowerSeries.HasSubst f := PowerSeries.HasSubst.of_constantCoeff_zero hf
    have hmk : (PowerSeries.mk fun n ↦ ((0 : ℕ) : S) ^ n) = 1 := by
      ext n
      cases n <;> simp
    rw [hmk, ← PowerSeries.coe_substAlgHom hsf, map_one]
    ext e
    rw [MvPowerSeries.coeff_subst ha0]
    have hzero_sub : ∀ u : (∅ : Finset ℕ+) →₀ ℕ, u = 0 := fun u ↦ Subsingleton.elim u 0
    rw [finsum_eq_single _ 0 (fun u hu ↦ absurd (hzero_sub u) hu)]
    rw [MvPowerSeries.coeff_restrictSeries, geodeSeries_def, MvPowerSeries.coeff_geodeSeries]
    simp [MvPowerSeries.coeff_one]
  · let s : Finset ℕ+ :=
      Finset.univ.image (fun i : Fin (2 * a) ↦ (⟨(i : ℕ) + 1, Nat.succ_pos _⟩ : ℕ+))
    have hne_s : Nonempty s :=
      ⟨⟨⟨1, Nat.succ_pos 0⟩, Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩⟩⟩
    have hgsupp : ∀ k : ℕ+, k ∉ s → g k = 0 := by
      intro k hks
      have hk : ¬ ((k : ℕ) ≤ 2 * a) := by
        intro hle
        apply hks
        have hkpos : 0 < (k : ℕ) := k.pos
        refine Finset.mem_image.mpr ⟨⟨(k : ℕ) - 1, by omega⟩,
          Finset.mem_univ _, Subtype.ext (Nat.sub_add_cancel hkpos)⟩
      dsimp only [g]
      rw [ite_eq_right hk]
    rw [subst_eq_subst_restrictSeries s hg0 hgsupp, restrictSeries_geodeSeries s R]
    let eFin : Fin (2 * a) ≃ s :=
      { toFun := fun i ↦ ⟨⟨(i : ℕ) + 1, Nat.succ_pos _⟩,
          Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
        invFun := fun k ↦ ⟨(k.1 : ℕ) - 1, by
          obtain ⟨i, _, hi⟩ := Finset.mem_image.mp k.2
          have hi' : (i : ℕ) + 1 = (k.1 : ℕ) := congrArg PNat.val hi
          omega⟩
        left_inv := fun i ↦ Fin.ext (Nat.add_sub_cancel _ 1)
        right_inv := fun k ↦ Subtype.ext (Subtype.ext (Nat.sub_add_cancel k.1.pos)) }
    have hpq : ∀ i : Fin (2 * a), geodeArity (eFin i).1 = twoAArity a i := fun i ↦ by
      rw [geodeArity_apply, twoAArity_apply]
      rfl
    rw [← renameEquiv_geodeSeries R eFin (twoAArity a) (fun i : s ↦ geodeArity i.1) hpq]
    have hb : MvPowerSeries.HasSubst (fun i : s ↦ g i.1) :=
      MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦ hg0 i.1
    rw [subst_renameEquiv eFin hb]
    have hcomp :
        (fun i : s ↦ g i.1) ∘ eFin = fun i : Fin (2 * a) ↦ (alternSign a i : S) • f := by
      ext i
      have hle : ((eFin i).1 : ℕ) ≤ 2 * a := by
        have := i.isLt
        dsimp [eFin]
        omega
      simp only [Function.comp_apply, g, ite_eq_left hle, alternSign_cast]
      rfl
    rw [hcomp]
    exact conj3 a hf

/-! ### $2a$-variate Lagrange inversion coefficient formula -/

private lemma sum_twoAArity_mul_eq (a : ℕ) (m : Fin (2 * a) → ℕ) :
    ∑ i : Fin (2 * a), twoAArity a i * m i =
      (∑ i : Fin (2 * a), ((i : ℕ) + 1) * m i) + ∑ i : Fin (2 * a), m i := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [twoAArity_apply]
  ring

/-- Lagrange inversion closed form for the $2a$-variate Hyper-Catalan coefficient
(`geode.tex:304–308`): for `m : Fin (2 * a) → ℕ` with `n = ∑ i, m i` and
`s = ∑ i, (i + 1) * m i`,
$$C[m_1, \dots, m_{2a}]
  = \frac{\binom{n}{m_1, \dots, m_{2a}} \binom{s + n + 1}{s + 1}}{s + n + 1}.$$ -/
theorem hyperCatalan_twoA_eq_rat (a : ℕ) (m : Fin (2 * a) → ℕ) :
    (Nat.hyperCatalan (twoAArity a) (∑ i : Fin (2 * a), Finsupp.single i (m i)) : ℚ) =
      ((Nat.multinomial Finset.univ m : ℕ) : ℚ) *
        (((1 + ∑ i : Fin (2 * a), ((i : ℕ) + 2) * m i).choose
          (1 + ∑ i : Fin (2 * a), ((i : ℕ) + 1) * m i) : ℕ) : ℚ) /
        ((1 + ∑ i : Fin (2 * a), ((i : ℕ) + 2) * m i : ℕ) : ℚ) := by
  classical
  let d : Fin (2 * a) →₀ ℕ := ∑ i : Fin (2 * a), Finsupp.single i (m i)
  have hd_apply : ∀ i : Fin (2 * a), d i = m i := fun i ↦ by
    simp [d, Finset.sum_apply', Finsupp.single_apply]
  have hdeg : d.degree = ∑ i : Fin (2 * a), m i := by
    rw [Finsupp.degree_eq_weight_one, Finsupp.weight_apply,
      Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hd_apply i, smul_eq_mul, mul_one]
  have hw : d.weight (twoAArity a) = ∑ i : Fin (2 * a), ((i : ℕ) + 2) * m i := by
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hd_apply i, twoAArity_apply, smul_eq_mul, mul_comm]
  have hmult : d.multinomial = Nat.multinomial Finset.univ m := by
    rw [Finsupp.multinomial_eq_of_support_subset (Finset.subset_univ d.support)]
    exact Nat.multinomial_congr fun i _ ↦ hd_apply i
  have hnat := Nat.one_add_weight_mul_hyperCatalan (twoAArity a) d
  rw [hdeg, hw, hmult] at hnat
  have hsum_rel :
      ∑ i : Fin (2 * a), ((i : ℕ) + 2) * m i =
        (∑ i : Fin (2 * a), ((i : ℕ) + 1) * m i) + ∑ i : Fin (2 * a), m i := by
    simpa [twoAArity_apply] using sum_twoAArity_mul_eq a m
  have hle : ∑ i : Fin (2 * a), m i ≤ 1 + ∑ i : Fin (2 * a), ((i : ℕ) + 2) * m i := by
    omega
  have hsub :
      (1 + ∑ i : Fin (2 * a), ((i : ℕ) + 2) * m i) - (∑ i : Fin (2 * a), m i) =
        1 + ∑ i : Fin (2 * a), ((i : ℕ) + 1) * m i := by
    omega
  have hchoose :
      (1 + ∑ i : Fin (2 * a), ((i : ℕ) + 2) * m i).choose (∑ i : Fin (2 * a), m i) =
        (1 + ∑ i : Fin (2 * a), ((i : ℕ) + 2) * m i).choose
          (1 + ∑ i : Fin (2 * a), ((i : ℕ) + 1) * m i) := by
    rw [← Nat.choose_symm hle, hsub]
  rw [add_comm (∑ i : Fin (2 * a), ((i : ℕ) + 2) * m i) 1, hchoose] at hnat
  have hpos : ((1 + ∑ i : Fin (2 * a), ((i : ℕ) + 2) * m i : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by omega)
  have hq :
      ((Nat.hyperCatalan (twoAArity a) d : ℚ) *
          ((1 + ∑ i : Fin (2 * a), ((i : ℕ) + 2) * m i : ℕ) : ℚ)) =
        ((Nat.multinomial Finset.univ m : ℕ) : ℚ) *
          (((1 + ∑ i : Fin (2 * a), ((i : ℕ) + 2) * m i).choose
            (1 + ∑ i : Fin (2 * a), ((i : ℕ) + 1) * m i) : ℕ) : ℚ) := by
    exact_mod_cast (mul_comm (Nat.hyperCatalan (twoAArity a) d) _).trans hnat
  exact eq_div_of_mul_eq hpos hq

/-- Literal $(2a + 1)$-part multinomial Lagrange inversion formula for the $2a$-variate
Hyper-Catalan coefficient (`geode.tex:304–308`):
$$C[m_1, \dots, m_{2a}]
  = \frac{\binom{1 + 2 m_1 + 3 m_2 + \cdots + (2a + 1) m_{2a}}
      {m_1, m_2, \dots, m_{2a},\, 1 + m_1 + 2 m_2 + \cdots + (2a) m_{2a}}}
    {1 + 2 m_1 + 3 m_2 + \cdots + (2a + 1) m_{2a}}.$$ -/
theorem hyperCatalan_twoA_eq_multinomial_rat (a : ℕ) (m : Fin (2 * a) → ℕ) :
    (Nat.hyperCatalan (twoAArity a) (∑ i : Fin (2 * a), Finsupp.single i (m i)) : ℚ) =
      ((Nat.multinomial Finset.univ
        (Option.elim' (1 + ∑ i : Fin (2 * a), ((i : ℕ) + 1) * m i) m) : ℕ) : ℚ) /
        ((1 + ∑ i : Fin (2 * a), ((i : ℕ) + 2) * m i : ℕ) : ℚ) := by
  classical
  let f : Option (Fin (2 * a)) → ℕ :=
    Option.elim' (1 + ∑ i : Fin (2 * a), ((i : ℕ) + 1) * m i) m
  have huniv :
      (Finset.univ : Finset (Option (Fin (2 * a)))) =
        insert none (Finset.univ.image some) := by
    ext x
    cases x <;> simp
  have hnotmem : (none : Option (Fin (2 * a))) ∉ Finset.univ.image some := by simp
  have hmult_ins :
      Nat.multinomial Finset.univ f =
        (f none + ∑ x ∈ Finset.univ.image some, f x).choose (f none) *
          Nat.multinomial (Finset.univ.image some) f := by
    rw [huniv]
    exact Nat.multinomial_insert hnotmem f
  have hsum_img : ∑ x ∈ Finset.univ.image some, f x = ∑ i : Fin (2 * a), m i := by
    rw [Finset.sum_image (fun x _ y _ h ↦ Option.some.inj h)]
    rfl
  have hmult_img :
      Nat.multinomial (Finset.univ.image some) f = Nat.multinomial Finset.univ m := by
    have hspec1 := Nat.multinomial_spec (Finset.univ.image some) f
    have hspec2 := Nat.multinomial_spec Finset.univ m
    have hprod :
        ∏ x ∈ Finset.univ.image some, (f x).factorial =
          ∏ i : Fin (2 * a), (m i).factorial := by
      rw [Finset.prod_image (fun x _ y _ h ↦ Option.some.inj h)]
      rfl
    rw [hprod, hsum_img, ← hspec2] at hspec1
    exact mul_left_cancel₀ (Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _).ne' hspec1
  have hsum_rel :
      f none + ∑ x ∈ Finset.univ.image some, f x =
        1 + ∑ i : Fin (2 * a), ((i : ℕ) + 2) * m i := by
    rw [hsum_img]
    have h2 :
        ∑ i : Fin (2 * a), ((i : ℕ) + 2) * m i =
          (∑ i : Fin (2 * a), ((i : ℕ) + 1) * m i) + ∑ i : Fin (2 * a), m i := by
      simpa [twoAArity_apply] using sum_twoAArity_mul_eq a m
    dsimp [f]
    omega
  rw [hmult_ins, hsum_rel, hmult_img, hyperCatalan_twoA_eq_rat]
  simp only [f, Option.elim'_none, Nat.cast_mul, mul_comm]

/-- Signed $(2a + 1)$-part multinomial Lagrange inversion formula for the $2a$-variate
Hyper-Catalan coefficient (`geode.tex:304–308`), equating the alternating sign
$(-1)^{m_1 + m_3 + \cdots + m_{2a-1}}$ with $(-1)^{\sum_{i=1}^{2a} i m_i}$:
$$(-1)^{m_1 + m_3 + \cdots + m_{2a-1}} C[m_1, \dots, m_{2a}]
  = \frac{(-1)^{\sum_{i=1}^{2a} i m_i}
    \binom{1 + 2 m_1 + 3 m_2 + \cdots + (2a + 1) m_{2a}}
      {m_1, m_2, \dots, m_{2a},\, 1 + m_1 + 2 m_2 + \cdots + (2a) m_{2a}}}
    {1 + 2 m_1 + 3 m_2 + \cdots + (2a + 1) m_{2a}}.$$ -/
theorem hyperCatalan_twoA_signed_eq_multinomial_rat (a : ℕ) (m : Fin (2 * a) → ℕ) :
    (-1 : ℚ) ^ (∑ k : Fin a, m ⟨2 * (k : ℕ), by have hk := k.isLt; omega⟩) *
        (Nat.hyperCatalan (twoAArity a) (∑ i : Fin (2 * a), Finsupp.single i (m i)) : ℚ) =
      (-1 : ℚ) ^ (∑ i : Fin (2 * a), ((i : ℕ) + 1) * m i) *
        ((Nat.multinomial Finset.univ
          (Option.elim' (1 + ∑ i : Fin (2 * a), ((i : ℕ) + 1) * m i) m) : ℕ) : ℚ) /
        ((1 + ∑ i : Fin (2 * a), ((i : ℕ) + 2) * m i : ℕ) : ℚ) := by
  have hparity :
      ∑ i : Fin (2 * a), ((i : ℕ) + 1) * m i =
        (∑ k : Fin a, m ⟨2 * (k : ℕ), by have hk := k.isLt; omega⟩) +
          2 * ∑ k : Fin a,
            ((k : ℕ) * m ⟨2 * (k : ℕ), by have hk := k.isLt; omega⟩ +
              ((k : ℕ) + 1) * m ⟨2 * (k : ℕ) + 1, by have hk := k.isLt; omega⟩) := by
    rw [sum_finTwoMul a (fun i ↦ ((i : ℕ) + 1) * m i), Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only
    ring
  have hsign :
      (-1 : ℚ) ^ (∑ i : Fin (2 * a), ((i : ℕ) + 1) * m i) =
        (-1 : ℚ) ^ (∑ k : Fin a, m ⟨2 * (k : ℕ), by have hk := k.isLt; omega⟩) := by
    rw [hparity, pow_add, pow_mul]
    simp
  rw [hyperCatalan_twoA_eq_multinomial_rat, hsign, mul_div_assoc]

end Papers.arxiv_2506_17862
