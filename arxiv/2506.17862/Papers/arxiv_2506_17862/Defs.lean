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

public import PaperLib.Combinatorics.Enumerative.HyperCatalan.Defs
public import PaperLib.Combinatorics.Enumerative.HyperCatalan.ClosedForm
public import PaperLib.Combinatorics.Enumerative.HyperCatalan.Geode

/-!
# Notation, Specializations, and Small Examples for the Geode Conjectures

This module specializes the multivariate Hyper-Catalan and Geode infrastructure from the concrete
leaf modules `PaperLib.Combinatorics.Enumerative.HyperCatalan.Defs`, `ClosedForm`, and `Geode`
to the setting of *Proofs Of Three Geode Conjectures* (`arXiv:2506.17862`):
- the shifted index arity map $k \mapsto k + 1$ for $0 = 1 - \alpha + \sum_{k \ge 1} t_k
  \alpha^{k+1}$ (`k = a` indexed on `ℕ+` or two-variable `Fin 2` slices `(a + 1, a + 2)`);
- the bi-indexed coefficients `C2 a b m₁ m₂` and `G2 a b m₁ m₂` (representing
  $C[0,\dots,m_a,\dots,m_b]$ and $G[0,\dots,m_a,\dots,m_b]$ at arities $a + 1, b + 1$), and in
  particular `C12 = C2 1 2` and `G12 = G2 1 2` ($t_1, t_2$ with arities $2, 3$);
- the closed-form Lagrange inversion extraction of `C2` (`C2_eq_div`, `C12_eq_rat`), the
  homogeneous degree-$n$ polynomials `polyP a n t₁ t₂` in $\mathbb{Q}[t_a, t_{a+1}]$, the exact
  linear factorization $P_n(t_a, t_{a+1}) = (t_a + t_{a+1}) Q_n(t_a, t_{a+1})$ relating $C$ and
  $G$ coefficients, and the explicit $n = 3$ and $n = 4$ factorizations for $(a, b) = (1, 2)$.

## Main declarations

- `Papers.arxiv_2506_17862.geodeArity`, `Papers.arxiv_2506_17862.twoArity`: shifted
  1-based arity map $k \mapsto k + 1$ and its two-variable specialization.
- `Papers.arxiv_2506_17862.hyperCatalan`, `Papers.arxiv_2506_17862.geode`,
  `Papers.arxiv_2506_17862.hyperCatalanSeries`, `Papers.arxiv_2506_17862.geodeSeries`:
  1-based countably-indexed Hyper-Catalan and Geode series satisfying `S = 1 + S₁ G`.
- `Papers.arxiv_2506_17862.C2`, `Papers.arxiv_2506_17862.G2`,
  `Papers.arxiv_2506_17862.C12`, `Papers.arxiv_2506_17862.G12`: bi-indexed Hyper-Catalan and
  Geode numbers matching $G[0,\dots,m_s,0,\dots,m_t]$ and $G[m_1, m_2]$.
- `Papers.arxiv_2506_17862.C2_eq_div`, `Papers.arxiv_2506_17862.C12_eq_rat`,
  `Papers.arxiv_2506_17862.hyperCatalan_consecutive_eq_rat`: Lagrange inversion
  binomial–factorial formulas.
- `Papers.arxiv_2506_17862.polyP`, `Papers.arxiv_2506_17862.polyP_one_two_three`,
  `Papers.arxiv_2506_17862.polyP_one_two_four`: degree-$n$ homogeneous polynomial and Section 1
  witness factorizations for $n = 3, 4$.

## Source correspondence

- `geode.tex` (`arXiv:2506.17862`, `\end{document}` at line 466):
  - Section 1 notation (`geode.tex:194–205`): `geodeArity`, `hyperCatalanSeries`, `geodeSeries`,
    `hyperCatalanSeries_eq_one_add_linearVarSum_mul_geodeSeries`.
  - Section 1 Lagrange inversion expansion (`geode.tex:206–213`) and Section 2 generalized
    expansion (`geode.tex:250–260`): `C2_eq_div`, `C12_eq_rat`,
    `hyperCatalan_consecutive_eq_rat`, `polyP`.
  - Section 1 $n = 3, 4$ examples (`geode.tex:215–220`): `polyP_one_two_three`,
    `polyP_one_two_four`.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2506_17862

/-- Shifted 1-based arity function $k \mapsto k + 1$ corresponding to the equation
$0 = 1 - \alpha + \sum_{k \ge 1} t_k \alpha^{k+1}$. -/
def geodeArity (k : ℕ+) : ℕ := (k : ℕ) + 1

@[simp]
theorem geodeArity_apply (k : ℕ+) : geodeArity k = (k : ℕ) + 1 := rfl

/-- The countable Hyper-Catalan number $C[m]$ indexed by finitely supported multi-indices
`m : ℕ+ →₀ ℕ` for the arity map $k \mapsto k + 1$. -/
noncomputable def hyperCatalan (m : ℕ+ →₀ ℕ) : ℕ :=
  Nat.hyperCatalan geodeArity m

/-- The countable Geode number $G[m]$ indexed by finitely supported multi-indices
`m : ℕ+ →₀ ℕ` for the arity map $k \mapsto k + 1$. -/
noncomputable def geode (m : ℕ+ →₀ ℕ) : ℕ :=
  Nat.geode geodeArity m

/-- The full Hyper-Catalan generating series $\mathbf{S}[t_1, t_2, \dots]$ over `R`. -/
noncomputable def hyperCatalanSeries (R : Type*) [CommSemiring R] : MvPowerSeries ℕ+ R :=
  MvPowerSeries.hyperCatalanSeries geodeArity R

/-- The full Geode series $\mathbf{G}[t_1, t_2, \dots]$ over `R`. -/
noncomputable def geodeSeries (R : Type*) [CommSemiring R] : MvPowerSeries ℕ+ R :=
  MvPowerSeries.geodeSeries geodeArity R

/-- Unfolding formula for `Papers.arxiv_2506_17862.hyperCatalanSeries`. -/
theorem hyperCatalanSeries_def (R : Type*) [CommSemiring R] :
    hyperCatalanSeries R = MvPowerSeries.hyperCatalanSeries geodeArity R := rfl

/-- Unfolding formula for `Papers.arxiv_2506_17862.geodeSeries`. -/
theorem geodeSeries_def (R : Type*) [CommSemiring R] :
    geodeSeries R = MvPowerSeries.geodeSeries geodeArity R := rfl

/-- Coefficient extraction for `Papers.arxiv_2506_17862.hyperCatalanSeries`. -/
@[simp, grind =]
theorem coeff_hyperCatalanSeries (R : Type*) [CommSemiring R] (d : ℕ+ →₀ ℕ) :
    MvPowerSeries.coeff d (hyperCatalanSeries R) = (hyperCatalan d : R) := rfl

/-- Coefficient extraction for `Papers.arxiv_2506_17862.geodeSeries`. -/
@[simp, grind =]
theorem coeff_geodeSeries (R : Type*) [CommSemiring R] (d : ℕ+ →₀ ℕ) :
    MvPowerSeries.coeff d (geodeSeries R) = (geode d : R) := rfl

/-- The constant coefficient of `Papers.arxiv_2506_17862.hyperCatalanSeries` is `1`. -/
@[simp, grind =]
theorem constantCoeff_hyperCatalanSeries (R : Type*) [CommSemiring R] :
    MvPowerSeries.constantCoeff (hyperCatalanSeries R) = 1 :=
  MvPowerSeries.constantCoeff_hyperCatalanSeries geodeArity R

/-- The constant coefficient of `Papers.arxiv_2506_17862.geodeSeries` is `1`. -/
@[simp, grind =]
theorem constantCoeff_geodeSeries (R : Type*) [CommSemiring R] :
    MvPowerSeries.constantCoeff (geodeSeries R) = 1 :=
  MvPowerSeries.constantCoeff_geodeSeries geodeArity R

/-- Unfolding formula for `Papers.arxiv_2506_17862.hyperCatalan`. -/
theorem hyperCatalan_def (m : ℕ+ →₀ ℕ) :
    hyperCatalan m = Nat.hyperCatalan geodeArity m := rfl

/-- Unfolding formula for `Papers.arxiv_2506_17862.geode`. -/
theorem geode_def (m : ℕ+ →₀ ℕ) :
    geode m = Nat.geode geodeArity m := rfl

/-- The Wildberger–Rubine factorization $\mathbf{S} = 1 + S_1 \mathbf{G}$ in infinitely many
1-based variables $t_1, t_2, \dots$ over any commutative semiring `R`. -/
theorem hyperCatalanSeries_eq_one_add_linearVarSum_mul_geodeSeries (R : Type*) [CommSemiring R] :
    hyperCatalanSeries R = 1 + MvPowerSeries.linearVarSum ℕ+ R * geodeSeries R :=
  MvPowerSeries.hyperCatalanSeries_eq_one_add_linearVarSum_mul_geodeSeries geodeArity

/-- Restricting `geodeSeries R` to a nonempty finite subset `s : Finset ℕ+` recovers the finite
Geode series `MvPowerSeries.geodeSeries (fun i : s ↦ geodeArity i.1) R`. -/
theorem restrictSeries_geodeSeries (s : Finset ℕ+) [Nonempty s] (R : Type*) [CommSemiring R] :
    MvPowerSeries.restrictSeries s (geodeSeries R) =
      MvPowerSeries.geodeSeries (fun i : s ↦ geodeArity i.1) R := by
  have hnat :
      MvPowerSeries.restrictSeries s (geodeSeries ℕ) =
        MvPowerSeries.geodeSeries (fun i : s ↦ geodeArity i.1) ℕ := by
    refine MvPowerSeries.geodeSeries_unique (fun i : s ↦ geodeArity i.1) ?_
    have h1 := congrArg (MvPowerSeries.restrictSeries s)
      (hyperCatalanSeries_eq_one_add_linearVarSum_mul_geodeSeries ℕ)
    rw [map_add, map_one, map_mul, hyperCatalanSeries_def,
      MvPowerSeries.restrictSeries_hyperCatalanSeries,
      MvPowerSeries.restrictSeries_linearVarSum] at h1
    exact h1
  ext e
  have hcoef := congrArg (fun F ↦ Nat.cast (R := R) (MvPowerSeries.coeff e F)) hnat
  simpa [MvPowerSeries.coeff_restrictSeries, geodeSeries] using hcoef

/-- Two-arity map `Fin 2 → ℕ` sending index `0` to `a + 1` and index `1` to `b + 1`. -/
def twoArity (a b : ℕ) : Fin 2 → ℕ := ![a + 1, b + 1]

/-- Unfolding formula for `twoArity`. -/
theorem twoArity_def (a b : ℕ) : twoArity a b = ![a + 1, b + 1] := rfl

@[simp]
theorem twoArity_zero (a b : ℕ) : twoArity a b 0 = a + 1 := rfl

@[simp]
theorem twoArity_one (a b : ℕ) : twoArity a b 1 = b + 1 := rfl

/-- The two-variable Hyper-Catalan series $\mathbf{S}[t_1, t_2]$ solves
$S = 1 + t_1 S^2 + t_2 S^3$ (`geode.tex:201`). -/
theorem hyperCatalanSeries_two_eq (R : Type*) [CommSemiring R] :
    MvPowerSeries.hyperCatalanSeries (twoArity 1 2) R =
      1 + (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) R) *
          MvPowerSeries.hyperCatalanSeries (twoArity 1 2) R ^ 2 +
        (MvPowerSeries.X (1 : Fin 2) : MvPowerSeries (Fin 2) R) *
          MvPowerSeries.hyperCatalanSeries (twoArity 1 2) R ^ 3 := by
  simpa [Fin.sum_univ_two, twoArity, add_assoc] using
    MvPowerSeries.hyperCatalanSeries_eq_of_finite (R := R) (twoArity 1 2)

/-- The two-variable Wildberger–Rubine factorization
$\mathbf{S}[t_1, t_2] = 1 + (t_1 + t_2) \mathbf{G}[t_1, t_2]$ (`geode.tex:203`). -/
theorem hyperCatalanSeries_two_eq_one_add_mul_geodeSeries (R : Type*) [CommSemiring R] :
    MvPowerSeries.hyperCatalanSeries (twoArity 1 2) R =
      1 + ((MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) R) +
          MvPowerSeries.X (1 : Fin 2)) *
        MvPowerSeries.geodeSeries (twoArity 1 2) R := by
  simpa [Fin.sum_univ_two] using
    MvPowerSeries.hyperCatalanSeries_eq_one_add_sum_mul_geodeSeries (R := R) (twoArity 1 2)

/-- The two-parameter Hyper-Catalan number $C_2(a, b, m_1, m_2)$ at arities `a + 1` and `b + 1`
for arbitrary `a b : ℕ`. When `0 < a` and `a < b`, this coincides with the countable coefficient
`hyperCatalan (Finsupp.single ⟨a, ha⟩ m₁ + Finsupp.single ⟨b, hb⟩ m₂)`. -/
noncomputable def C2 (a b m₁ m₂ : ℕ) : ℕ :=
  Nat.hyperCatalan (twoArity a b) (Finsupp.single 0 m₁ + Finsupp.single 1 m₂)

/-- The two-parameter Geode number $G_2(a, b, m_1, m_2)$ at arities `a + 1` and `b + 1` for
arbitrary `a b : ℕ`. When `0 < a` and `a < b`, this coincides with
`geode (Finsupp.single ⟨a, ha⟩ m₁ + Finsupp.single ⟨b, hb⟩ m₂)`. -/
noncomputable def G2 (a b m₁ m₂ : ℕ) : ℕ :=
  Nat.geode (twoArity a b) (Finsupp.single 0 m₁ + Finsupp.single 1 m₂)

/-- The specialized two-variable Hyper-Catalan number $C[m_1, m_2]$ for variables $t_1, t_2$. -/
noncomputable abbrev C12 (m₁ m₂ : ℕ) : ℕ := C2 1 2 m₁ m₂

/-- The specialized two-variable Geode number $G[m_1, m_2]$ for variables $t_1, t_2$. -/
noncomputable abbrev G12 (m₁ m₂ : ℕ) : ℕ := G2 1 2 m₁ m₂

/-- Unfolding formula for `C2`. -/
theorem C2_def (a b m₁ m₂ : ℕ) :
    C2 a b m₁ m₂ =
      Nat.hyperCatalan (twoArity a b) (Finsupp.single 0 m₁ + Finsupp.single 1 m₂) := rfl

/-- Unfolding formula for `G2`. -/
theorem G2_def (a b m₁ m₂ : ℕ) :
    G2 a b m₁ m₂ =
      Nat.geode (twoArity a b) (Finsupp.single 0 m₁ + Finsupp.single 1 m₂) := rfl

private lemma fin2_pair_ne_zero (m₁ m₂ : ℕ) (h : m₁ + m₂ ≠ 0) :
    Finsupp.single (0 : Fin 2) m₁ + Finsupp.single (1 : Fin 2) m₂ ≠ 0 := by
  intro h0
  have h00 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h0
  have h01 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h0
  simp at h00 h01
  omega

private lemma degree_fin2_pair (m₁ m₂ : ℕ) :
    (Finsupp.single (0 : Fin 2) m₁ + Finsupp.single (1 : Fin 2) m₂).degree = m₁ + m₂ := by
  classical
  simp [map_add (Finsupp.degree : (Fin 2 →₀ ℕ) →+ ℕ)]

private lemma weight_fin2_pair (a b m₁ m₂ : ℕ) :
    (Finsupp.single (0 : Fin 2) m₁ + Finsupp.single (1 : Fin 2) m₂).weight (twoArity a b) =
      (a + 1) * m₁ + (b + 1) * m₂ := by
  rw [Finsupp.weight_apply, Finsupp.sum_add_index' (by simp) (fun _ _ _ ↦ by ring),
    Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp), twoArity_zero,
    twoArity_one]
  ring

private lemma multinomial_fin2_pair (m₁ m₂ : ℕ) :
    (Finsupp.single (0 : Fin 2) m₁ + Finsupp.single (1 : Fin 2) m₂).multinomial =
      (m₁ + m₂).choose m₂ := by
  classical
  let d : Fin 2 →₀ ℕ := Finsupp.single 0 m₁ + Finsupp.single 1 m₂
  have hsub : d.support ⊆ ({0, 1} : Finset (Fin 2)) := fun x _ ↦ by fin_cases x <;> simp
  rw [show (Finsupp.single (0 : Fin 2) m₁ + Finsupp.single (1 : Fin 2) m₂) = d from rfl,
    Finsupp.multinomial_eq_of_support_subset hsub]
  have hbin := Nat.binomial_eq_choose (f := d) (by decide : (0 : Fin 2) ≠ 1)
  have hd0 : d 0 = m₁ := by simp [d]
  have hd1 : d 1 = m₂ := by simp [d]
  rw [hd0, hd1] at hbin
  rw [hbin, ← Nat.choose_symm (Nat.le_add_right m₁ m₂), Nat.add_sub_cancel_left]

/-- For distinct 1-based indices `a ≠ b : ℕ+`, the countable Hyper-Catalan coefficient at
$m_1 e_a + m_2 e_b$ agrees with `C2 a b m₁ m₂`. -/
theorem hyperCatalan_two_eq_C2 (a b : ℕ+) (hab : a ≠ b) (m₁ m₂ : ℕ) :
    hyperCatalan (Finsupp.single a m₁ + Finsupp.single b m₂) = C2 a b m₁ m₂ := by
  classical
  let d1 : ℕ+ →₀ ℕ := Finsupp.single a m₁ + Finsupp.single b m₂
  let d2 : Fin 2 →₀ ℕ := Finsupp.single 0 m₁ + Finsupp.single 1 m₂
  by_cases hsum : m₁ + m₂ = 0
  · obtain rfl : m₁ = 0 := by omega
    obtain rfl : m₂ = 0 := by omega
    simp [hyperCatalan, C2]
  · have hd1 : d1 ≠ 0 := by
      intro h0
      have ha := congrArg (fun f : ℕ+ →₀ ℕ ↦ f a) h0
      have hb := congrArg (fun f : ℕ+ →₀ ℕ ↦ f b) h0
      simp [d1, Finsupp.single_eq_of_ne hab, Finsupp.single_eq_of_ne hab.symm] at ha hb
      omega
    have hd2 : d2 ≠ 0 := fin2_pair_ne_zero m₁ m₂ hsum
    have hdeg1 : d1.degree = m₁ + m₂ := by
      simp [d1, map_add (Finsupp.degree : (ℕ+ →₀ ℕ) →+ ℕ)]
    have hdeg2 : d2.degree = m₁ + m₂ := degree_fin2_pair m₁ m₂
    have hw1 : d1.weight geodeArity = (a + 1) * m₁ + (b + 1) * m₂ := by
      rw [Finsupp.weight_apply, Finsupp.sum_add_index' (by simp) (fun _ _ _ ↦ by ring),
        Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp), geodeArity_apply,
        geodeArity_apply]
      ring
    have hw2 : d2.weight (twoArity a b) = (a + 1) * m₁ + (b + 1) * m₂ :=
      weight_fin2_pair a b m₁ m₂
    have hm1 : d1.multinomial = (m₁ + m₂).choose m₂ := by
      have hsub : d1.support ⊆ ({a, b} : Finset ℕ+) := fun x hx ↦ by
        simp only [d1, Finsupp.mem_support_iff, Finsupp.add_apply] at hx
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_contra hnot
        push Not at hnot
        simp [Finsupp.single_eq_of_ne hnot.1, Finsupp.single_eq_of_ne hnot.2] at hx
      rw [Finsupp.multinomial_eq_of_support_subset hsub]
      have hbin := Nat.binomial_eq_choose (f := d1) hab
      have hda : d1 a = m₁ := by simp [d1, Finsupp.single_eq_of_ne hab]
      have hdb : d1 b = m₂ := by simp [d1, Finsupp.single_eq_of_ne hab.symm]
      rw [hda, hdb] at hbin
      rw [hbin, ← Nat.choose_symm (Nat.le_add_right m₁ m₂), Nat.add_sub_cancel_left]
    have hm2 : d2.multinomial = (m₁ + m₂).choose m₂ := multinomial_fin2_pair m₁ m₂
    rw [hyperCatalan_def, Nat.hyperCatalan_eq_div geodeArity hd1, hdeg1, hw1, hm1, C2_def,
      Nat.hyperCatalan_eq_div (twoArity a b) hd2, hdeg2, hw2, hm2]

private lemma hyperCatalan_two_step (a b : ℕ+) (hab : a ≠ b) (m₁ m₂ : ℕ) :
    hyperCatalan (Finsupp.single a (m₁ + 1) + Finsupp.single b m₂) =
      geode (Finsupp.single a m₁ + Finsupp.single b m₂) +
        if m₂ = 0 then 0 else geode (Finsupp.single a (m₁ + 1) + Finsupp.single b (m₂ - 1)) := by
  classical
  let d := Finsupp.single a (m₁ + 1) + Finsupp.single b m₂
  have hd : d ≠ 0 := by
    intro h0
    have ha := congrArg (fun f : ℕ+ →₀ ℕ ↦ f a) h0
    simp [d, Finsupp.single_eq_of_ne hab] at ha
  rw [hyperCatalan_def, Nat.hyperCatalan_eq_sum_geode geodeArity hd]
  by_cases hm2 : m₂ = 0
  · subst hm2
    have hsupp : d.support = {a} := by
      ext x
      simp only [d, Finsupp.mem_support_iff, Finsupp.single_zero, add_zero, Finset.mem_singleton]
      constructor
      · intro hx
        by_contra hne
        simp [Finsupp.single_eq_of_ne hne] at hx
      · rintro rfl; simp
    rw [ite_eq_left rfl, add_zero, hsupp, Finset.sum_singleton]
    have hsub : d - Finsupp.single a 1 = Finsupp.single a m₁ + Finsupp.single b 0 := by
      ext x
      rw [Finsupp.coe_tsub, Pi.sub_apply]
      by_cases hxa : x = a
      · subst hxa; simp [d]
      · simp [d, Finsupp.single_eq_of_ne hxa]
    rw [hsub, geode_def]
  · have hsupp : d.support = {a, b} := by
      ext x
      simp only [d, Finsupp.mem_support_iff, Finsupp.add_apply, Finset.mem_insert,
        Finset.mem_singleton]
      by_cases hxa : x = a
      · subst hxa; simp [Finsupp.single_eq_of_ne hab]
      · by_cases hxb : x = b
        · subst hxb; simp [Finsupp.single_eq_of_ne hab.symm, hm2]
        · simp [Finsupp.single_eq_of_ne hxa, Finsupp.single_eq_of_ne hxb, hxa, hxb]
    rw [ite_eq_right hm2, hsupp, Finset.sum_pair hab]
    have hsub1 : d - Finsupp.single a 1 = Finsupp.single a m₁ + Finsupp.single b m₂ := by
      ext x
      rw [Finsupp.coe_tsub, Pi.sub_apply]
      by_cases hxa : x = a
      · subst hxa; simp [d, Finsupp.single_eq_of_ne hab]
      · by_cases hxb : x = b
        · subst hxb; simp [d, Finsupp.single_eq_of_ne hab.symm]
        · simp [d, Finsupp.single_eq_of_ne hxa, Finsupp.single_eq_of_ne hxb]
    have hsub2 : d - Finsupp.single b 1 =
        Finsupp.single a (m₁ + 1) + Finsupp.single b (m₂ - 1) := by
      ext x
      rw [Finsupp.coe_tsub, Pi.sub_apply]
      by_cases hxa : x = a
      · subst hxa; simp [d, Finsupp.single_eq_of_ne hab]
      · by_cases hxb : x = b
        · subst hxb; simp [d, Finsupp.single_eq_of_ne hab.symm]
        · simp [d, Finsupp.single_eq_of_ne hxa, Finsupp.single_eq_of_ne hxb]
    rw [hsub1, hsub2, geode_def, geode_def]

private lemma C2_two_step (a b m₁ m₂ : ℕ) :
    C2 a b (m₁ + 1) m₂ =
      G2 a b m₁ m₂ + if m₂ = 0 then 0 else G2 a b (m₁ + 1) (m₂ - 1) := by
  classical
  let d : Fin 2 →₀ ℕ := Finsupp.single 0 (m₁ + 1) + Finsupp.single 1 m₂
  have hd : d ≠ 0 := fin2_pair_ne_zero (m₁ + 1) m₂ (by omega)
  rw [C2_def, Nat.hyperCatalan_eq_sum_geode (twoArity a b) hd]
  by_cases hm2 : m₂ = 0
  · subst hm2
    have hsupp : d.support = {0} := by
      ext x
      fin_cases x <;> simp [d]
    rw [ite_eq_left rfl, add_zero, hsupp, Finset.sum_singleton]
    have hsub : d - Finsupp.single 0 1 = Finsupp.single 0 m₁ + Finsupp.single 1 0 := by
      ext x; fin_cases x <;> simp [d]
    rw [hsub, G2_def]
  · have hsupp : d.support = {0, 1} := by
      ext x; fin_cases x <;> simp [d, hm2]
    rw [ite_eq_right hm2, hsupp, Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1)]
    have hsub1 : d - Finsupp.single 0 1 = Finsupp.single 0 m₁ + Finsupp.single 1 m₂ := by
      ext x; fin_cases x <;> simp [d]
    have hsub2 : d - Finsupp.single 1 1 =
        Finsupp.single 0 (m₁ + 1) + Finsupp.single 1 (m₂ - 1) := by
      ext x; fin_cases x <;> simp [d]
    rw [hsub1, hsub2, G2_def, G2_def]

private lemma geode_two_eq_G2_aux (a b : ℕ+) (hab : a ≠ b) :
    ∀ n m₁ m₂ : ℕ, m₁ + m₂ = n →
      geode (Finsupp.single a m₁ + Finsupp.single b m₂) = G2 a b m₁ m₂ := by
  intro n
  induction n with
  | zero =>
    intro m₁ m₂ h
    obtain rfl : m₁ = 0 := by omega
    obtain rfl : m₂ = 0 := by omega
    simp [geode, G2]
  | succ n _ =>
    intro m₁ m₂ h
    induction m₂ generalizing m₁ with
    | zero =>
      have hc := hyperCatalan_two_eq_C2 a b hab (m₁ + 1) 0
      rw [hyperCatalan_two_step a b hab m₁ 0, C2_two_step a b m₁ 0,
        ite_eq_left rfl, ite_eq_left rfl, add_zero, add_zero] at hc
      exact hc
    | succ k ihk =>
      have hc := hyperCatalan_two_eq_C2 a b hab (m₁ + 1) (k + 1)
      rw [hyperCatalan_two_step a b hab m₁ (k + 1), C2_two_step a b m₁ (k + 1),
        ite_eq_right (Nat.succ_ne_zero k), ite_eq_right (Nat.succ_ne_zero k),
        Nat.add_sub_cancel] at hc
      have hprev : geode (Finsupp.single a (m₁ + 1) + Finsupp.single b k) =
          G2 a b (m₁ + 1) k := ihk (m₁ + 1) (by omega)
      omega

/-- For distinct 1-based indices `a ≠ b : ℕ+`, the countable Geode coefficient at $m_1 e_a +
m_2 e_b$ agrees with `G2 a b m₁ m₂`. -/
theorem geode_two_eq_G2 (a b : ℕ+) (hab : a ≠ b) (m₁ m₂ : ℕ) :
    geode (Finsupp.single a m₁ + Finsupp.single b m₂) = G2 a b m₁ m₂ :=
  geode_two_eq_G2_aux a b hab (m₁ + m₂) m₁ m₂ rfl

/-- Lagrange inversion closed form for `C2 a b m₁ m₂` when `m₁ + m₂ ≠ 0`:
`(m₁ + m₂) * C2 a b m₁ m₂ =
  (m₁ + m₂).choose m₂ * ((a + 1) * m₁ + (b + 1) * m₂).choose (m₁ + m₂ - 1)`. -/
theorem mul_C2_eq_choose (a b m₁ m₂ : ℕ) (h : m₁ + m₂ ≠ 0) :
    (m₁ + m₂) * C2 a b m₁ m₂ =
      (m₁ + m₂).choose m₂ * ((a + 1) * m₁ + (b + 1) * m₂).choose (m₁ + m₂ - 1) := by
  have hc := Nat.degree_mul_hyperCatalan (twoArity a b) (fin2_pair_ne_zero m₁ m₂ h)
  rw [degree_fin2_pair, weight_fin2_pair, multinomial_fin2_pair] at hc
  exact hc

/-- Exact division form of `C2 a b m₁ m₂` matching Lagrange inversion extraction. -/
theorem C2_eq_div (a b m₁ m₂ : ℕ) (h : m₁ + m₂ ≠ 0) :
    C2 a b m₁ m₂ =
      (m₁ + m₂).choose m₂ * ((a + 1) * m₁ + (b + 1) * m₂).choose (m₁ + m₂ - 1) / (m₁ + m₂) := by
  rw [← mul_C2_eq_choose a b m₁ m₂ h, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero h)]

/-- Companion closed form $(1 + (a + 1) m_1 + (b + 1) m_2) C_2(a, b, m_1, m_2) =
\binom{m_1 + m_2}{m_2} \binom{1 + (a + 1) m_1 + (b + 1) m_2}{m_1 + m_2}$. -/
theorem one_add_mul_C2_eq (a b m₁ m₂ : ℕ) :
    (1 + ((a + 1) * m₁ + (b + 1) * m₂)) * C2 a b m₁ m₂ =
      (m₁ + m₂).choose m₂ * (1 + ((a + 1) * m₁ + (b + 1) * m₂)).choose (m₁ + m₂) := by
  have hc := Nat.one_add_weight_mul_hyperCatalan (twoArity a b)
    (Finsupp.single 0 m₁ + Finsupp.single 1 m₂)
  rw [degree_fin2_pair, weight_fin2_pair, multinomial_fin2_pair,
    add_comm ((a + 1) * m₁ + (b + 1) * m₂) 1] at hc
  exact hc

/-- Closed form for `C12 m₁ m₂` (arities `2, 3`):
`(1 + 2 * m₁ + 3 * m₂) * C12 m₁ m₂ =
  (m₁ + m₂).choose m₂ * (1 + 2 * m₁ + 3 * m₂).choose (m₁ + m₂)`. -/
theorem one_add_mul_C12_eq (m₁ m₂ : ℕ) :
    (1 + 2 * m₁ + 3 * m₂) * C12 m₁ m₂ =
      (m₁ + m₂).choose m₂ * (1 + 2 * m₁ + 3 * m₂).choose (m₁ + m₂) := by
  simpa [C12, add_assoc] using one_add_mul_C2_eq 1 2 m₁ m₂

/-- Rational binomial closed form for `Nat.hyperCatalan ![a, a + 1]` at consecutive arities
`(a, a + 1)` with `1 ≤ a` and `k ≤ n`:
`(Nat.hyperCatalan ![a, a + 1] (Finsupp.single 0 (n - k) + Finsupp.single 1 k) : ℚ) =
  n.choose k * (a * n + 1 + k).choose ((a - 1) * n + 1 + k) / (a * n + 1 + k)`. -/
theorem hyperCatalan_consecutive_eq_rat (a : ℕ) (ha : 1 ≤ a) (n k : ℕ) (hk : k ≤ n) :
    (Nat.hyperCatalan ![a, a + 1] (Finsupp.single 0 (n - k) + Finsupp.single 1 k) : ℚ) =
      ((n.choose k : ℚ) * ((a * n + 1 + k).choose ((a - 1) * n + 1 + k) : ℚ)) /
        ((a * n + 1 + k : ℕ) : ℚ) := by
  classical
  let d : Fin 2 →₀ ℕ := Finsupp.single 0 (n - k) + Finsupp.single 1 k
  have h1 := Nat.one_add_weight_mul_hyperCatalan ![a, a + 1] d
  have hdeg : d.degree = n := by
    rw [show d = Finsupp.single (0 : Fin 2) (n - k) + Finsupp.single (1 : Fin 2) k from rfl,
      degree_fin2_pair, Nat.sub_add_cancel hk]
  have hw : d.weight ![a, a + 1] = a * n + k := by
    rw [Finsupp.weight_apply, Finsupp.sum_add_index' (by simp) (fun _ _ _ ↦ by ring),
      Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul]
    rw [mul_add, mul_one, ← add_assoc, add_comm ((n - k) * a) (k * a), ← Nat.add_mul,
      Nat.add_sub_cancel' hk, mul_comm n a]
  have hm : d.multinomial = n.choose k := by
    rw [show d = Finsupp.single (0 : Fin 2) (n - k) + Finsupp.single (1 : Fin 2) k from rfl,
      multinomial_fin2_pair, Nat.sub_add_cancel hk]
  rw [hdeg, hw, hm, add_comm 1 (a * n + k)] at h1
  have hbot : a * n + 1 + k - n = (a - 1) * n + 1 + k := by
    rw [show a * n = (a - 1) * n + n from by
      calc a * n = (a - 1 + 1) * n := by rw [Nat.sub_add_cancel ha]
      _ = (a - 1) * n + n := by rw [Nat.add_mul, one_mul]]
    omega
  have hchoose_symm : (a * n + 1 + k).choose ((a - 1) * n + 1 + k) =
      (a * n + 1 + k).choose n := by
    rw [← hbot, Nat.choose_symm (by nlinarith)]
  rw [hchoose_symm]
  have hpos : ((a * n + 1 + k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [eq_div_iff hpos]
  rw [show a * n + 1 + k = a * n + k + 1 by omega]
  exact_mod_cast (mul_comm (Nat.hyperCatalan ![a, a + 1] d) (a * n + k + 1)).trans h1

/-- Rational identity expressing `C12 (n - k) k` (arities `2, 3`, `k ≤ n`) as
$\frac{\binom{n}{k}\binom{2n+1+k}{n+1+k}}{2n+1+k}$. -/
theorem C12_eq_rat (n k : ℕ) (hk : k ≤ n) :
    (C12 (n - k) k : ℚ) =
      ((n.choose k : ℚ) * ((2 * n + 1 + k).choose (n + 1 + k) : ℚ)) /
        ((2 * n + 1 + k : ℕ) : ℚ) := by
  have h := hyperCatalan_consecutive_eq_rat 2 (by omega) n k hk
  simpa [C12, C2, twoArity] using h

/-- The degree-`n` homogeneous polynomial $P_n(u, v)$ at consecutive arities `(a, a + 1)`:
$$P_n(u, v) = \sum_{k=0}^n
  \frac{\binom{n}{k}\binom{an+1+k}{(a-1)n+1+k}}{an+1+k}\, u^{n-k} v^k.$$ -/
def polyP (a n : ℕ) (u v : ℚ) : ℚ :=
  ∑ k ∈ Finset.range (n + 1),
    ((n.choose k : ℚ) * ((a * n + 1 + k).choose ((a - 1) * n + 1 + k) : ℚ) /
      ((a * n + 1 + k : ℕ) : ℚ)) * u ^ (n - k) * v ^ k

/-- Unfolding formula for `polyP`. -/
theorem polyP_def (a n : ℕ) (u v : ℚ) :
    polyP a n u v = ∑ k ∈ Finset.range (n + 1),
      ((n.choose k : ℚ) * ((a * n + 1 + k).choose ((a - 1) * n + 1 + k) : ℚ) /
        ((a * n + 1 + k : ℕ) : ℚ)) * u ^ (n - k) * v ^ k := rfl

/-- `polyP a n u v` equals the homogeneous degree-`n` Hyper-Catalan sum
$\sum_{k=0}^n C_{a, a+1}[n-k, k] u^{n-k} v^k$ for all `1 ≤ a`. -/
theorem polyP_eq_sum_hyperCatalan (a : ℕ) (ha : 1 ≤ a) (n : ℕ) (u v : ℚ) :
    polyP a n u v = ∑ k ∈ Finset.range (n + 1),
      (Nat.hyperCatalan ![a, a + 1] (Finsupp.single 0 (n - k) + Finsupp.single 1 k) : ℚ) *
        u ^ (n - k) * v ^ k := by
  rw [polyP_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [hyperCatalan_consecutive_eq_rat a ha n k hkn]

/-- For $a = 2$ (arities $2, 3$), `polyP 2 n t₁ t₂` equals
$\sum_{k=0}^n C[n - k, k]\, t_1^{n - k} t_2^k$ (`geode.tex:207–213`). -/
theorem polyP_two_eq_sum_C12 (n : ℕ) (t₁ t₂ : ℚ) :
    polyP 2 n t₁ t₂ =
      ∑ k ∈ Finset.range (n + 1), (C12 (n - k) k : ℚ) * t₁ ^ (n - k) * t₂ ^ k := by
  simpa [C12, C2, twoArity] using polyP_eq_sum_hyperCatalan 2 (by omega) n t₁ t₂

/-- Explicit degree-$3$ factorization for `C12` (arities `2, 3`):
$\sum_{m_1 + m_2 = 3} C[m_1, m_2] t_1^{m_1} t_2^{m_2}
  = (t_1 + t_2)(5 t_1^2 + 16 t_1 t_2 + 12 t_2^2)$. -/
theorem polyP_one_two_three (t₁ t₂ : ℚ) :
    (C12 3 0 : ℚ) * t₁ ^ 3 + (C12 2 1 : ℚ) * t₁ ^ 2 * t₂ +
        (C12 1 2 : ℚ) * t₁ * t₂ ^ 2 + (C12 0 3 : ℚ) * t₂ ^ 3 =
      (t₁ + t₂) * (5 * t₁ ^ 2 + 16 * t₁ * t₂ + 12 * t₂ ^ 2) := by
  have h30 : (C12 3 0 : ℚ) = 5 := by
    have h := C12_eq_rat 3 0 (by decide)
    rw [show Nat.choose 7 4 = 35 by decide, show Nat.choose 3 0 = 1 by decide] at h
    norm_num at h; exact h
  have h21 : (C12 2 1 : ℚ) = 21 := by
    have h := C12_eq_rat 3 1 (by decide)
    rw [show Nat.choose 8 5 = 56 by decide, show Nat.choose 3 1 = 3 by decide] at h
    norm_num at h; exact h
  have h12 : (C12 1 2 : ℚ) = 28 := by
    have h := C12_eq_rat 3 2 (by decide)
    rw [show Nat.choose 9 6 = 84 by decide, show Nat.choose 3 2 = 3 by decide] at h
    norm_num at h; exact h
  have h03 : (C12 0 3 : ℚ) = 12 := by
    have h := C12_eq_rat 3 3 (by decide)
    rw [show Nat.choose 10 7 = 120 by decide, show Nat.choose 3 3 = 1 by decide] at h
    norm_num at h; exact h
  rw [h30, h21, h12, h03]
  ring

/-- Explicit degree-$3$ factorization of `polyP 2 3 t₁ t₂` (`geode.tex:215–217`). -/
theorem polyP_two_three (t₁ t₂ : ℚ) :
    polyP 2 3 t₁ t₂ = (t₁ + t₂) * (5 * t₁ ^ 2 + 16 * t₁ * t₂ + 12 * t₂ ^ 2) := by
  rw [polyP_two_eq_sum_C12]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  simpa [pow_zero, pow_one, mul_one, add_assoc] using polyP_one_two_three t₁ t₂

/-- Explicit degree-$4$ factorization for `C12` (arities `2, 3`):
$\sum_{m_1 + m_2 = 4} C[m_1, m_2] t_1^{m_1} t_2^{m_2}
  = (t_1 + t_2)(14 t_1^3 + 70 t_1^2 t_2 + 110 t_1 t_2^2 + 55 t_2^3)$. -/
theorem polyP_one_two_four (t₁ t₂ : ℚ) :
    (C12 4 0 : ℚ) * t₁ ^ 4 + (C12 3 1 : ℚ) * t₁ ^ 3 * t₂ +
        (C12 2 2 : ℚ) * t₁ ^ 2 * t₂ ^ 2 + (C12 1 3 : ℚ) * t₁ * t₂ ^ 3 +
        (C12 0 4 : ℚ) * t₂ ^ 4 =
      (t₁ + t₂) * (14 * t₁ ^ 3 + 70 * t₁ ^ 2 * t₂ + 110 * t₁ * t₂ ^ 2 + 55 * t₂ ^ 3) := by
  have h40 : (C12 4 0 : ℚ) = 14 := by
    have h := C12_eq_rat 4 0 (by decide)
    rw [show Nat.choose 9 5 = 126 by decide, show Nat.choose 4 0 = 1 by decide] at h
    norm_num at h; exact h
  have h31 : (C12 3 1 : ℚ) = 84 := by
    have h := C12_eq_rat 4 1 (by decide)
    rw [show Nat.choose 10 6 = 210 by decide, show Nat.choose 4 1 = 4 by decide] at h
    norm_num at h; exact h
  have h22 : (C12 2 2 : ℚ) = 180 := by
    have h := C12_eq_rat 4 2 (by decide)
    rw [show Nat.choose 11 7 = 330 by decide, show Nat.choose 4 2 = 6 by decide] at h
    norm_num at h; exact h
  have h13 : (C12 1 3 : ℚ) = 165 := by
    have h := C12_eq_rat 4 3 (by decide)
    rw [show Nat.choose 12 8 = 495 by decide, show Nat.choose 4 3 = 4 by decide] at h
    norm_num at h; exact h
  have h04 : (C12 0 4 : ℚ) = 55 := by
    have h := C12_eq_rat 4 4 (by decide)
    rw [show Nat.choose 13 9 = 715 by decide, show Nat.choose 4 4 = 1 by decide] at h
    norm_num at h; exact h
  rw [h40, h31, h22, h13, h04]
  ring

/-- Explicit degree-$4$ factorization of `polyP 2 4 t₁ t₂` (`geode.tex:218–220`). -/
theorem polyP_two_four (t₁ t₂ : ℚ) :
    polyP 2 4 t₁ t₂ =
      (t₁ + t₂) * (14 * t₁ ^ 3 + 70 * t₁ ^ 2 * t₂ + 110 * t₁ * t₂ ^ 2 + 55 * t₂ ^ 3) := by
  rw [polyP_two_eq_sum_C12]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  simpa [pow_zero, pow_one, mul_one, add_assoc] using polyP_one_two_four t₁ t₂

end Papers.arxiv_2506_17862
