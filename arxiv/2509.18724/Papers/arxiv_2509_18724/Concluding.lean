module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Guoqing Wang, "Semigroup rings and algebraically independent sequences with respect to idempotents
in commutative semigroups", arXiv:2509.18724 (v1), https://arxiv.org/abs/2509.18724v1. Original
paper
copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2509_18724/README.md. -/

public import Papers.arxiv_2509_18724.SpecialClasses

/-!
# Concluding Remarks: Clifford Erdős–Burgess Equality, Conjecture 2, and Nilsemigroup Unions

Section 5 results, Conjecture 2, and the separating semilattice-of-cyclic-nilsemigroups example
of Guoqing Wang, "Semigroup rings and algebraically independent sequences with respect to
idempotents in commutative semigroups" (`arXiv:2509.18724v1`).

## Main declarations

* `Papers.arxiv_2509_18724.erdosBurgessConstant_le_of_injective`: monotonicity of the
  Erdős–Burgess constant $I(S)$ along injective semigroup homomorphisms.
* `Papers.arxiv_2509_18724.clifford_stabIn_idempotent_subset_idemp`,
  `Papers.arxiv_2509_18724.clifford_erdosBurgessConstant_le`,
  `Papers.arxiv_2509_18724.clifford_erdosBurgessConstant_eq`: Claim C and Clifford semigroup
  Erdős–Burgess bounds $I(S) \le d(S, R) + 1$ (under injective connecting maps) and equality
  $I(S) = d(S, K) + 1$ when $\mathrm{Char}(K) = p$ and $\exp(S) = p^t$.
* `Papers.arxiv_2509_18724.ConjectureTwo`, `Papers.arxiv_2509_18724.conjectureTwo_def`,
  `Papers.arxiv_2509_18724.conjectureTwo_iff_algZeroSumConst`: Conjecture 2 predicting exact
  equality in the relative-Davenport upper bound over splitting fields or prime-power
  characteristic fields.
* `Papers.arxiv_2509_18724.DisjointCyclicNil`,
  `Papers.arxiv_2509_18724.isPeriodic_disjointCyclicNil`,
  `Papers.arxiv_2509_18724.exam_one_counterexample`: finite union of $t$ cyclic nilsemigroups of
  order $n$ demonstrating $d(S, K) \le n < tn - 1 = \max_{a \in S} (\varepsilon_a(\psi(a) + 1) +
  d(\Gamma(H_a), K))$ for $t \ge 2$ and $n > 1$.

## Source correspondence

`Semigroupring.tex` (`arXiv:2509.18724v1`):
, , the remark following
, and .

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2509_18724

open AddCommSemigroup

private lemma univ_nonempty_of_pos {n : ℕ} (h : 0 < n) :
    (Finset.univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, h⟩⟩

section CliffordErdosBurgess
attribute [local instance] schutzenbergerGroupCommGroup

/-- The Erdős–Burgess constant is monotone under injective additive semigroup homomorphisms. -/
theorem erdosBurgessConstant_le_of_injective {S T : Type*} [AddCommSemigroup S]
    [AddCommSemigroup T] (φ : S →ₙ+ T) (hφ : Function.Injective φ) :
    erdosBurgessConstant S ≤ erdosBurgessConstant T := by
  rw [erdosBurgessConstant_def, erdosBurgessConstant_def]
  refine le_sInf ?_
  rintro d ⟨m, rfl, hm_pos, hm⟩
  refine sInf_le ⟨m, rfl, hm_pos, fun V hV ↦ hm (φ ∘ V) fun I hI hid ↦ ?_⟩
  apply hV I hI
  have hsum : φ (finsetSum I hI V) = finsetSum I hI (φ ∘ V) :=
    AddCommSemigroup.map_finsetSum φ I hI V
  have heq : φ (finsetSum I hI V + finsetSum I hI V) = φ (finsetSum I hI V) := by
    rw [map_add, hsum]; exact hid.eq
  exact hφ heq

/-- **Claim C**: in a periodic commutative Clifford semigroup whose connecting homomorphisms
$\gamma_f^e : H_e \to H_f$ ($f \le e$) are injective, every idempotent stabilizer $\mathrm{St}(e)$
consists exclusively of idempotents. -/
theorem clifford_stabIn_idempotent_subset_idemp {S : Type*} [AddCommSemigroup S]
    (hP : Semigroup.IsPeriodic (Multiplicative S)) (hReg : Semigroup.IsRegular (Multiplicative S))
    (hInj : let instInv :=
        (Semigroup.hasUniqueInverses_iff_isRegular_and_comm.mpr
          ⟨hReg, fun _ _ _ _ ↦ mul_comm _ _⟩).toInverseSemigroup
      let hC : @Semigroup.IsCliffordSemigroup (Multiplicative S) instInv :=
        fun _ _ _ ↦ mul_comm _ _
      ∀ ⦃e f : Semigroup.IdempotentPoset (Multiplicative S)⦄ (hfe : f ≤ e),
        Function.Injective (@Semigroup.IsCliffordSemigroup.connectingMap
          (Multiplicative S) instInv hC e f hfe))
    {e : S} (he : IsIdempotentElem (Multiplicative.ofAdd e)) :
    stabIn S {e} ⊆ {x : S | IsIdempotentElem (Multiplicative.ofAdd x)} := by
  intro g hg
  rw [mem_stabIn_iff] at hg
  have hge : g + e = e := by simpa using hg e rfl
  let instInv :=
    (Semigroup.hasUniqueInverses_iff_isRegular_and_comm.mpr
      ⟨hReg, fun _ _ _ _ ↦ mul_comm _ _⟩).toInverseSemigroup
  let hC : @Semigroup.IsCliffordSemigroup (Multiplicative S) instInv :=
    fun _ _ _ ↦ mul_comm _ _
  let x₀ : S := AddSemigroup.idemp hP g
  have hx₀_idem : IsIdempotentElem (Multiplicative.ofAdd x₀) :=
    AddSemigroup.isIdempotentElem_idemp hP g
  have hmemSub : Semigroup.MemSubgroup (Multiplicative.ofAdd g) :=
    (isRegular_iff_forall_memSubgroup S).mp hReg g
  have hhip := AddSemigroup.hasIndexPeriod_monogenicIndex_period hP g
  let k := AddSemigroup.monogenicIndex hP g
  let r := AddSemigroup.monogenicPeriod hP g
  have hk1 : k = 1 := hhip.memSubgroup_iff_index_eq_one.mp hmemSub
  have hr_idem : IsIdempotentElem (Multiplicative.ofAdd (AddSemigroup.posNsmul r g)) := by
    change Semigroup.ppow (Multiplicative.ofAdd g) r *
        Semigroup.ppow (Multiplicative.ofAdd g) r = Semigroup.ppow (Multiplicative.ofAdd g) r
    rw [← Semigroup.ppow_add]
    refine (Semigroup.ppow_eq_of_ge_of_modEq hhip.1
      (by
        change (k : ℕ) ≤ (r : ℕ)
        rw [hk1, PNat.one_coe]; exact r.pos)
      (by
        change (k : ℕ) ≤ (r : ℕ) + (r : ℕ)
        rw [hk1, PNat.one_coe]
        have := r.pos; omega) ?_).symm
    rw [PNat.add_coe, Nat.ModEq, Nat.add_mod_right]
  have hx₀_eq : x₀ = AddSemigroup.posNsmul r g :=
    (AddSemigroup.idemp_unique hP rfl hr_idem).symm
  have hgx₀ : g = x₀ + g := by
    have h1r := hhip.1
    rw [show AddSemigroup.monogenicIndex hP g = 1 from hk1] at h1r
    rw [Semigroup.ppow_one, Semigroup.ppow_add, Semigroup.ppow_one] at h1r
    have h1r' : g = g + AddSemigroup.posNsmul r g := congrArg Multiplicative.toAdd h1r
    rw [← hx₀_eq] at h1r'; rw [add_comm x₀ g]; exact h1r'
  have hg_mem : Multiplicative.ofAdd g ∈ Semigroup.greenHClass (Multiplicative.ofAdd x₀) := by
    have hid_J : Semigroup.GreenJLE (Multiplicative.ofAdd x₀) (Multiplicative.ofAdd g) := by
      rcases eq_or_lt_of_le (show 1 ≤ (r : ℕ) from r.pos) with hr1 | hr1
      · have hreq : r = 1 := PNat.eq hr1.symm
        rw [hx₀_eq, hreq, AddSemigroup.posNsmul_one]
      · let r' : ℕ+ := ⟨(r : ℕ) - 1, Nat.sub_pos_of_lt hr1⟩
        have hr_eq : r = 1 + r' := PNat.eq (by
          change (r : ℕ) = 1 + ((r : ℕ) - 1); omega)
        rw [hx₀_eq, hr_eq, AddSemigroup.posNsmul_add, AddSemigroup.posNsmul_one]
        exact Semigroup.greenJLE_mul_right (Multiplicative.ofAdd g)
          (Multiplicative.ofAdd (AddSemigroup.posNsmul r' g))
    exact greenJ_ofAdd_iff_greenH.mp ⟨by
      have hle := Semigroup.greenJLE_mul_right (Multiplicative.ofAdd x₀) (Multiplicative.ofAdd g)
      rwa [← ofAdd_add, ← hgx₀] at hle, hid_J⟩
  have hpns_fix : ∀ n : ℕ+, AddSemigroup.posNsmul n g + e = e := fun n ↦ by
    induction n using PNat.recOn with
    | one => simpa using hge
    | succ m ih => rw [AddSemigroup.posNsmul_succ, add_assoc, hge, ih]
  have hx₀_e : x₀ + e = e := hpns_fix (AddSemigroup.idempExp hP g)
  let ePos : Semigroup.IdempotentPoset (Multiplicative S) := ⟨Multiplicative.ofAdd e, he⟩
  let xPos : Semigroup.IdempotentPoset (Multiplicative S) := ⟨Multiplicative.ofAdd x₀, hx₀_idem⟩
  have hfe : ePos ≤ xPos := Semigroup.IdempotentPoset.le_iff.mpr
    ⟨Multiplicative.toAdd.injective (by change e + x₀ = e; rw [add_comm, hx₀_e]),
     Multiplicative.toAdd.injective (by change x₀ + e = e; exact hx₀_e)⟩
  let gSub : Semigroup.IdempotentPoset.MaximalSubgroup xPos := ⟨Multiplicative.ofAdd g, hg_mem⟩
  let oneSub : Semigroup.IdempotentPoset.MaximalSubgroup xPos :=
    ⟨xPos.val, Semigroup.mem_greenHClass_self _⟩
  have hmap_eq : @Semigroup.IsCliffordSemigroup.connectingMap (Multiplicative S) instInv hC
      xPos ePos hfe gSub =
    @Semigroup.IsCliffordSemigroup.connectingMap (Multiplicative S) instInv hC
      xPos ePos hfe oneSub := by
    apply Semigroup.IdempotentPoset.MaximalSubgroup.ext
    change Multiplicative.ofAdd g * Multiplicative.ofAdd e =
      Multiplicative.ofAdd x₀ * Multiplicative.ofAdd e
    exact congrArg Multiplicative.ofAdd (hge.trans hx₀_e.symm)
  have hsub_eq : gSub = oneSub := hInj hfe hmap_eq
  have hval_eq : g = x₀ := Multiplicative.ofAdd.injective (congrArg
    Semigroup.IdempotentPoset.MaximalSubgroup.val hsub_eq)
  rw [hval_eq]; exact hx₀_idem

/-- **Clifford Erdős–Burgess upper bound**: if $S$ is a periodic commutative Clifford semigroup
with injective connecting homomorphisms $\gamma_f^e$ ($f \le e$) and $R$ is any commutative unitary
ring, then $I(S) \le d(S, R) + 1$. -/
theorem clifford_erdosBurgessConstant_le {S : Type*} (R : Type*) [AddCommSemigroup S]
    {hP : Semigroup.IsPeriodic (Multiplicative S)} [CommRing R]
    (hReg : Semigroup.IsRegular (Multiplicative S))
    (hInj : let instInv :=
        (Semigroup.hasUniqueInverses_iff_isRegular_and_comm.mpr
          ⟨hReg, fun _ _ _ _ ↦ mul_comm _ _⟩).toInverseSemigroup
      let hC : @Semigroup.IsCliffordSemigroup (Multiplicative S) instInv :=
        fun _ _ _ ↦ mul_comm _ _
      ∀ ⦃e f : Semigroup.IdempotentPoset (Multiplicative S)⦄ (hfe : f ≤ e),
        Function.Injective (@Semigroup.IsCliffordSemigroup.connectingMap
          (Multiplicative S) instInv hC e f hfe)) :
    erdosBurgessConstant S ≤ enatAlgZeroSumConst S R hP + 1 :=
  erdosBurgessConstant_le_enatAlgZeroSumConst_add_one S R hP
    fun _ he ↦ clifford_stabIn_idempotent_subset_idemp hP hReg hInj he

/-- **Clifford Erdős–Burgess equality**: if $S$ is a finite commutative Clifford semigroup with
injective connecting maps, $K$ is a field with $\mathrm{Char}(K) = p$, and $\exp(S) = p^t$ for some
prime $p$, then $I(S) = d(S, K) + 1$ in both $\mathbb{N}\infty$ and $\mathbb{N}$. -/
theorem clifford_erdosBurgessConstant_eq {S K : Type*} [AddCommSemigroup S] [Fintype S]
    {hP : Semigroup.IsPeriodic (Multiplicative S)} [Field K] {p : ℕ} (hp : p.Prime)
    [CharP K p] (ht : ∃ t : ℕ, (AddSemigroup.exponent S hP : ℕ) = p ^ t)
    (hReg : Semigroup.IsRegular (Multiplicative S))
    (hInj : let instInv :=
        (Semigroup.hasUniqueInverses_iff_isRegular_and_comm.mpr
          ⟨hReg, fun _ _ _ _ ↦ mul_comm _ _⟩).toInverseSemigroup
      let hC : @Semigroup.IsCliffordSemigroup (Multiplicative S) instInv :=
        fun _ _ _ ↦ mul_comm _ _
      ∀ ⦃e f : Semigroup.IdempotentPoset (Multiplicative S)⦄ (hfe : f ≤ e),
        Function.Injective (@Semigroup.IsCliffordSemigroup.connectingMap
          (Multiplicative S) instInv hC e f hfe)) :
    enatAlgZeroSumConst S K hP < ⊤ ∧ erdosBurgessConstant S < ⊤ ∧
      erdosBurgessConstant S = enatAlgZeroSumConst S K hP + 1 ∧
      (erdosBurgessConstant S).toNat = algZeroSumConst S K hP + 1 := by
  by_cases hEmpty : IsEmpty S
  · have hI : erdosBurgessConstant S = 1 :=
      le_antisymm (by
        rw [erdosBurgessConstant_def]
        exact sInf_le ⟨1, rfl, Nat.zero_lt_one, fun T _ ↦ IsEmpty.false (T 0)⟩)
        (one_le_erdosBurgessConstant S)
    rw [enatAlgZeroSumConst_eq_zero_of_isEmpty, algZeroSumConst_eq_zero_of_isEmpty, hI]
    exact ⟨WithTop.coe_lt_top 0, WithTop.coe_lt_top 1, by simp, by simp⟩
  · rw [not_isEmpty_iff] at hEmpty
    have hcond : IsSplittingField S hP K ∨
        ∃ q : ℕ, q.Prime ∧ CharP K q ∧ ∃ t : ℕ, (AddSemigroup.exponent S hP : ℕ) = q ^ t :=
      Or.inr ⟨p, hp, ‹CharP K p›, ht⟩
    obtain ⟨hfin, _, _, _, hsup_n, _⟩ := clifford_algZeroSumConst_eq_iSup hReg hcond
    have hle : erdosBurgessConstant S ≤ enatAlgZeroSumConst S K hP + 1 :=
      clifford_erdosBurgessConstant_le K hReg hInj
    obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (finSchutzenbergerInv S K hP)
    obtain ⟨e, he_mem, _, _, ⟨equivA⟩⟩ :=
      (clifford_epsilon_and_schutzenbergerGroup hP hReg a).2.2
    have hsubH : Semigroup.IsSubgroupSet (Semigroup.greenHClass (Multiplicative.ofAdd a)) :=
      (clifford_epsilon_and_schutzenbergerGroup hP hReg a).2.1
    let _ := maximalSubgroupCommGroup e
    let H := Additive (Semigroup.IdempotentPoset.MaximalSubgroup e)
    have hfinG : Finite (Semigroup.IdempotentPoset.MaximalSubgroup e) :=
      Finite.of_injective (fun x : Semigroup.IdempotentPoset.MaximalSubgroup e ↦ x.val)
        fun _ _ h ↦ Semigroup.IdempotentPoset.MaximalSubgroup.ext h
    have hfinH : Finite H := @Finite.of_equiv _ _ hfinG Additive.ofMul
    obtain ⟨hdvd, _⟩ := maximalSubgroup_exponent_dvd_and_lt_top hP hcond e
    obtain ⟨t, ht_eq⟩ := ht
    have hpH : IsAddPGroup p H := IsAddPGroup.of_exponent_dvd_pow (ht_eq ▸ hdvd)
    let φ : H →ₙ+ S := ⟨fun x ↦ Multiplicative.toAdd x.toMul.val, fun _ _ ↦ rfl⟩
    have hφ_inj : Function.Injective φ := fun x y h ↦
      Additive.toMul.injective (Semigroup.IdempotentPoset.MaximalSubgroup.ext
        (Multiplicative.toAdd.injective h))
    have hH_le_I : erdosBurgessConstant H ≤ erdosBurgessConstant S :=
      erdosBurgessConstant_le_of_injective φ hφ_inj
    have hS_eq_H : enatAlgZeroSumConst S K hP = AddCommGroup.enatAlgZeroSumConst H K := by
      have hsch_eq : schutzenbergerInv S K hP a = AddCommGroup.enatAlgZeroSumConst H K := by
        rw [schutzenbergerInv_eq_of_isSubgroupSet_greenHClass S K hP hsubH]
        exact AddCommGroup.enatAlgZeroSumConst_congr K equivA
      have htoNat : (enatAlgZeroSumConst S K hP).toNat =
          (AddCommGroup.enatAlgZeroSumConst H K).toNat := by
        rw [← algZeroSumConst_def, hsup_n, ha, finSchutzenbergerInv_def, hsch_eq]
      have hH_lt : AddCommGroup.enatAlgZeroSumConst H K < ⊤ :=
        IsAddPGroup.enatAlgZeroSumConst_lt_top_of_charP hp hpH K
      rw [← ENat.natCast_toNat hfin.ne, ← ENat.natCast_toNat hH_lt.ne, htoNat]
    have hI_H : AddCommGroup.enatAlgZeroSumConst H K + 1 = erdosBurgessConstant H := by
      have hH_lt : AddCommGroup.enatAlgZeroSumConst H K < ⊤ :=
        IsAddPGroup.enatAlgZeroSumConst_lt_top_of_charP hp hpH K
      have halg : AddCommGroup.algZeroSumConst H K + 1 = AddCommGroup.davenportConstant H := by
        rw [IsAddPGroup.algZeroSumConst_eq_invariantFactorDavenportBound_sub_one hp hpH K,
          IsAddPGroup.davenportConstant_eq_invariantFactorDavenportBound hp hpH]
        have h1 : 1 ≤ AddCommGroup.invariantFactorDavenportBound H :=
          AddCommGroup.one_le_invariantFactorDavenportBound H
        omega
      rw [erdosBurgessConstant_eq_davenportConstant,
        AddCommSemigroup.davenportConstant_eq_addCommGroup,
        ← ENat.natCast_toNat hH_lt.ne, ← AddCommGroup.algZeroSumConst_def, ← Nat.cast_one,
        ← Nat.cast_add, halg]
    have heq_e : erdosBurgessConstant S = enatAlgZeroSumConst S K hP + 1 :=
      le_antisymm hle (by rw [hS_eq_H, hI_H]; exact hH_le_I)
    have hI_lt : erdosBurgessConstant S < ⊤ := by
      rw [heq_e]; exact ENat.add_lt_top.mpr ⟨hfin, WithTop.coe_lt_top 1⟩
    have heq_n : (erdosBurgessConstant S).toNat = algZeroSumConst S K hP + 1 := by
      rw [heq_e, algZeroSumConst_def, ENat.toNat_add hfin.ne (by simp), ENat.toNat_one]
    exact ⟨hfin, hI_lt, heq_e, heq_n⟩

end CliffordErdosBurgess

section ConjectureTwo

/-- **Conjecture 2**: for every finite commutative semigroup $S$ (`Type u`) and field $K$
(`Type v`), if either $K$ is a splitting field of $S$ or $\mathrm{Char}(K) = p$ with
$\exp(S) = p^t$ for a prime $p$, then
$d(S, K) = \max_{a \in S} \{\varepsilon_a D_{\bar{a}}(S/\mathcal{H}) + d(\Gamma(H_a), K)\}$. -/
def ConjectureTwo.{u, v} : Prop :=
  ∀ (S : Type u) (K : Type v) [AddCommSemigroup S] [Fintype S]
    (hP : Semigroup.IsPeriodic (Multiplicative S)) [Field K],
    (IsSplittingField S hP K ∨
      ∃ p : ℕ, p.Prime ∧ CharP K p ∧ ∃ t : ℕ, (AddSemigroup.exponent S hP : ℕ) = p ^ t) →
      enatAlgZeroSumConst S K hP =
        ⨆ a : S, (epsilon hP a : ℕ∞) *
          relDavenportConstant (greenHAddCon S).Quotient (greenHAddConMk S a) +
          schutzenbergerInv S K hP a

/-- Definitional unfolding of `ConjectureTwo`. -/
theorem conjectureTwo_def.{u, v} :
    ConjectureTwo.{u, v} =
      ∀ (S : Type u) (K : Type v) [AddCommSemigroup S] [Fintype S]
        (hP : Semigroup.IsPeriodic (Multiplicative S)) [Field K],
        (IsSplittingField S hP K ∨
          ∃ p : ℕ, p.Prime ∧ CharP K p ∧ ∃ t : ℕ, (AddSemigroup.exponent S hP : ℕ) = p ^ t) →
          enatAlgZeroSumConst S K hP =
            ⨆ a : S, (epsilon hP a : ℕ∞) *
              relDavenportConstant (greenHAddCon S).Quotient (greenHAddConMk S a) +
              schutzenbergerInv S K hP a := rfl

/-- Equivalence between `ConjectureTwo` in $\mathbb{N}\infty$ and the `ℕ` formulation via
`algZeroSumConst` and `Finset.univ.sup`. -/
@[simp] theorem conjectureTwo_iff_algZeroSumConst.{u, v} :
    ConjectureTwo.{u, v} ↔
      ∀ (S : Type u) (K : Type v) [AddCommSemigroup S] [Fintype S]
        (hP : Semigroup.IsPeriodic (Multiplicative S)) [Field K],
        (IsSplittingField S hP K ∨
          ∃ p : ℕ, p.Prime ∧ CharP K p ∧ ∃ t : ℕ, (AddSemigroup.exponent S hP : ℕ) = p ^ t) →
          algZeroSumConst S K hP =
            Finset.univ.sup (fun a : S ↦ epsilon hP a *
              ENat.toNat (relDavenportConstant (greenHAddCon S).Quotient (greenHAddConMk S a)) +
              finSchutzenbergerInv S K hP a) := by
  refine forall_congr' fun S ↦ forall_congr' fun K ↦ forall_congr' fun _ ↦
    forall_congr' fun _ ↦ forall_congr' fun hP ↦ forall_congr' fun _ ↦
    imp_congr_right fun hcond ↦ ?_
  obtain ⟨hfin, ⟨_, _, h3_e⟩, _⟩ := finite_enatAlgZeroSumConst_lt_top_and_bounds hcond
  have hB_lt : (⨆ a : S, (epsilon hP a : ℕ∞) *
      relDavenportConstant (greenHAddCon S).Quotient (greenHAddConMk S a) +
      schutzenbergerInv S K hP a) < ⊤ := by
    refine lt_of_le_of_lt h3_e (iSup_lt_iff.mpr ?_)
    let B : ℕ := Finset.univ.sup (fun a : S ↦ epsilon hP a * (finIdealChainDepth S a + 1) +
      finSchutzenbergerInv S K hP a)
    refine ⟨(B : ℕ∞), WithTop.coe_lt_top B, fun a ↦ ?_⟩
    have hpsi := (idealChainDepth_lt_top_of_finite a).ne
    have hsch := ((enatAlgZeroSumConst_lt_top_iff_forall_of_finite hP K).mp hfin a).ne
    have hcast : (epsilon hP a : ℕ∞) * (idealChainDepth S a + 1) + schutzenbergerInv S K hP a =
        ((epsilon hP a * (finIdealChainDepth S a + 1) +
          finSchutzenbergerInv S K hP a : ℕ) : ℕ∞) := by
      rw [finIdealChainDepth_def, finSchutzenbergerInv_def]; push_cast
      rw [ENat.natCast_toNat hpsi, ENat.natCast_toNat hsch]
    rw [hcast, Nat.cast_le]
    exact Finset.le_sup (f := fun a : S ↦ epsilon hP a * (finIdealChainDepth S a + 1) +
      finSchutzenbergerInv S K hP a) (Finset.mem_univ a)
  have hsup_eq : (⨆ a : S, (epsilon hP a : ℕ∞) *
        relDavenportConstant (greenHAddCon S).Quotient (greenHAddConMk S a) +
        schutzenbergerInv S K hP a).toNat =
      Finset.univ.sup (fun a : S ↦ epsilon hP a *
        ENat.toNat (relDavenportConstant (greenHAddCon S).Quotient (greenHAddConMk S a)) +
        finSchutzenbergerInv S K hP a) := by
    let g : S → ℕ∞ := fun a ↦ (epsilon hP a : ℕ∞) *
      relDavenportConstant (greenHAddCon S).Quotient (greenHAddConMk S a) +
      schutzenbergerInv S K hP a
    have hg_fin : ∀ a : S, g a < ⊤ := fun a ↦ lt_of_le_of_lt (le_iSup g a) hB_lt
    have hg_toNat : ∀ a : S, (g a).toNat = epsilon hP a *
        ENat.toNat (relDavenportConstant (greenHAddCon S).Quotient (greenHAddConMk S a)) +
        finSchutzenbergerInv S K hP a := fun a ↦ by
      have hsch := ((enatAlgZeroSumConst_lt_top_iff_forall_of_finite hP K).mp hfin a).ne
      by_cases heps : epsilon hP a = 0
      · dsimp only [g]; rw [heps, Nat.cast_zero, zero_mul, zero_add, zero_mul, zero_add,
          finSchutzenbergerInv_def]
      · have heps1 : epsilon hP a = 1 := by have := epsilon_le_one hP a; omega
        have hrel_ne : relDavenportConstant (greenHAddCon S).Quotient
            (greenHAddConMk S a) ≠ ⊤ := fun htop ↦ by
          have hg_top := (le_iSup g a).trans_lt hB_lt
          dsimp only [g] at hg_top
          rw [heps1, Nat.cast_one, one_mul, htop, top_add] at hg_top
          exact lt_irrefl ⊤ hg_top
        dsimp only [g]
        rw [heps1, Nat.cast_one, one_mul, one_mul, ENat.toNat_add hrel_ne hsch,
          finSchutzenbergerInv_def]
    refine le_antisymm ?_ (Finset.sup_le fun a _ ↦ ?_)
    · refine ENat.toNat_le_of_le_natCast (iSup_le fun a ↦ ?_)
      change g a ≤ _
      rw [← ENat.natCast_toNat (hg_fin a).ne, Nat.cast_le, hg_toNat a]
      exact Finset.le_sup (f := fun a : S ↦ epsilon hP a *
        ENat.toNat (relDavenportConstant (greenHAddCon S).Quotient (greenHAddConMk S a)) +
        finSchutzenbergerInv S K hP a) (Finset.mem_univ a)
    · rw [← hg_toNat a]
      exact ENat.toNat_le_of_le_natCast ((le_iSup g a).trans_eq (ENat.natCast_toNat hB_lt.ne).symm)
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [algZeroSumConst_def, h, hsup_eq]
  · rw [← ENat.natCast_toNat hfin.ne, ← ENat.natCast_toNat hB_lt.ne, ← algZeroSumConst_def, h,
      hsup_eq]

end ConjectureTwo

section NilsemigroupUnionExample
attribute [local instance] schutzenbergerGroupCommGroup

/-- Semilattice union $S = \bigsqcup_{i=0}^{t-1} \langle x_i \rangle$ of $t$ finite cyclic
nilsemigroups of order $n$, ordered so that $a +_S b = b$ when $a \in \langle x_i \rangle$,
$b \in \langle x_j \rangle$ with $i < j$. -/
@[ext] structure DisjointCyclicNil (t : ℕ) (n : ℕ+) : Type where
  /-- Component index $0 \le \mathrm{idx} < t$. -/
  idx : Fin t
  /-- Nilsemigroup step $0 \le \mathrm{val} < n$
  (representing $(\mathrm{val} + 1) x_{\mathrm{idx}}$). -/
  val : Fin n
  deriving DecidableEq

/-- Semigroup addition on `DisjointCyclicNil t n`. -/
def disjointCyclicNilAdd {t : ℕ} {n : ℕ+} (a b : DisjointCyclicNil t n) :
    DisjointCyclicNil t n :=
  if a.idx < b.idx then b
  else if b.idx < a.idx then a
  else ⟨a.idx, ⟨min (a.val.1 + b.val.1 + 1) ((n : ℕ) - 1), by have := n.pos; omega⟩⟩

private lemma disjointCyclicNilAdd_lt {t : ℕ} {n : ℕ+} {a b : DisjointCyclicNil t n}
    (h : a.idx < b.idx) : disjointCyclicNilAdd a b = b := by
  dsimp only [disjointCyclicNilAdd]; simp [h]

private lemma disjointCyclicNilAdd_gt {t : ℕ} {n : ℕ+} {a b : DisjointCyclicNil t n}
    (h : b.idx < a.idx) : disjointCyclicNilAdd a b = a := by
  dsimp only [disjointCyclicNilAdd]; simp [not_lt.mpr h.le, h]

private lemma disjointCyclicNilAdd_eq {t : ℕ} {n : ℕ+} {a b : DisjointCyclicNil t n}
    (h : a.idx = b.idx) :
    disjointCyclicNilAdd a b =
      ⟨a.idx, ⟨min (a.val.1 + b.val.1 + 1) ((n : ℕ) - 1), by have := n.pos; omega⟩⟩ := by
  dsimp only [disjointCyclicNilAdd]; simp [h]

/-- Commutative additive semigroup structure on `DisjointCyclicNil t n`. -/
instance (t : ℕ) (n : ℕ+) : AddCommSemigroup (DisjointCyclicNil t n) where
  add := disjointCyclicNilAdd
  add_comm a b := by
    change disjointCyclicNilAdd a b = disjointCyclicNilAdd b a
    rcases lt_trichotomy a.idx b.idx with hlt | heq | hgt
    · rw [disjointCyclicNilAdd_lt hlt, disjointCyclicNilAdd_gt hlt]
    · rw [disjointCyclicNilAdd_eq heq, disjointCyclicNilAdd_eq heq.symm]
      exact DisjointCyclicNil.ext heq (Fin.ext (by dsimp only; omega))
    · rw [disjointCyclicNilAdd_gt hgt, disjointCyclicNilAdd_lt hgt]
  add_assoc a b c := by
    change disjointCyclicNilAdd (disjointCyclicNilAdd a b) c =
      disjointCyclicNilAdd a (disjointCyclicNilAdd b c)
    rcases lt_trichotomy a.idx b.idx with hab | hab | hab <;>
      rcases lt_trichotomy b.idx c.idx with hbc | hbc | hbc
    · rw [disjointCyclicNilAdd_lt hab, disjointCyclicNilAdd_lt hbc,
        disjointCyclicNilAdd_lt (hab.trans hbc)]
    · rw [disjointCyclicNilAdd_lt hab, disjointCyclicNilAdd_eq hbc,
        disjointCyclicNilAdd_lt (hbc ▸ hab)]
    · rw [disjointCyclicNilAdd_lt hab, disjointCyclicNilAdd_gt hbc,
        disjointCyclicNilAdd_lt hab]
    · rw [disjointCyclicNilAdd_eq hab, disjointCyclicNilAdd_lt hbc]
      rw [disjointCyclicNilAdd_lt (hab.symm ▸ hbc), disjointCyclicNilAdd_lt (hab.symm ▸ hbc)]
    · have hac : a.idx = c.idx := hab.trans hbc
      rw [disjointCyclicNilAdd_eq hab, disjointCyclicNilAdd_eq hbc]
      let ab : DisjointCyclicNil t n :=
        ⟨a.idx, ⟨min (a.val.1 + b.val.1 + 1) ((n : ℕ) - 1), by have := n.pos; omega⟩⟩
      let bc : DisjointCyclicNil t n :=
        ⟨b.idx, ⟨min (b.val.1 + c.val.1 + 1) ((n : ℕ) - 1), by have := n.pos; omega⟩⟩
      change disjointCyclicNilAdd ab c = disjointCyclicNilAdd a bc
      rw [@disjointCyclicNilAdd_eq t n ab c hac, @disjointCyclicNilAdd_eq t n a bc hab]
      exact DisjointCyclicNil.ext rfl (Fin.ext (by dsimp only [ab, bc]; omega))
    · rw [disjointCyclicNilAdd_eq hab, disjointCyclicNilAdd_gt hbc,
        disjointCyclicNilAdd_gt (hab ▸ hbc), disjointCyclicNilAdd_eq hab]
    · rw [disjointCyclicNilAdd_gt hab, disjointCyclicNilAdd_lt hbc]
    · rw [disjointCyclicNilAdd_gt hab, disjointCyclicNilAdd_eq hbc]
      let bc : DisjointCyclicNil t n :=
        ⟨b.idx, ⟨min (b.val.1 + c.val.1 + 1) ((n : ℕ) - 1), by have := n.pos; omega⟩⟩
      change disjointCyclicNilAdd a c = disjointCyclicNilAdd a bc
      rw [@disjointCyclicNilAdd_gt t n a c (hbc ▸ hab), @disjointCyclicNilAdd_gt t n a bc hab]
    · rw [disjointCyclicNilAdd_gt hab, disjointCyclicNilAdd_gt hbc]
      rw [disjointCyclicNilAdd_gt (hbc.trans hab), disjointCyclicNilAdd_gt hab]

/-- Finite enumeration of `DisjointCyclicNil t n`. -/
instance (t : ℕ) (n : ℕ+) : Fintype (DisjointCyclicNil t n) :=
  Fintype.ofEquiv (Fin t × Fin n)
    { toFun := fun p ↦ ⟨p.1, p.2⟩
      invFun := fun a ↦ (a.idx, a.val)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

/-- `DisjointCyclicNil t n` is periodic. -/
theorem isPeriodic_disjointCyclicNil (t : ℕ) (n : ℕ+) :
    Semigroup.IsPeriodic (Multiplicative (DisjointCyclicNil t n)) :=
  Semigroup.IsPeriodic.of_finite _

private lemma disjointCyclicNil_add_same {t : ℕ} {n : ℕ+} {a b : DisjointCyclicNil t n}
    (hidx : a.idx = b.idx) :
    a + b = ⟨a.idx, ⟨min (a.val.1 + b.val.1 + 1) ((n : ℕ) - 1), by have := n.pos; omega⟩⟩ :=
  disjointCyclicNilAdd_eq hidx

private lemma disjointCyclicNil_add_of_lt {t : ℕ} {n : ℕ+} {a b : DisjointCyclicNil t n}
    (hlt : a.idx < b.idx) : a + b = b :=
  disjointCyclicNilAdd_lt hlt

private lemma greenJLE_disjointCyclicNil_iff {t : ℕ} {n : ℕ+}
    {a b : DisjointCyclicNil t n} :
    Semigroup.GreenJLE (Multiplicative.ofAdd a) (Multiplicative.ofAdd b) ↔
      b.idx.1 * (n : ℕ) + b.val.1 ≤ a.idx.1 * (n : ℕ) + a.val.1 := by
  have hlex : b.idx.1 * (n : ℕ) + b.val.1 ≤ a.idx.1 * (n : ℕ) + a.val.1 ↔
      a = b ∨ b.idx < a.idx ∨ (a.idx = b.idx ∧ b.val.1 < a.val.1) := by
    have ha := a.val.isLt; have hb := b.val.isLt
    constructor
    · intro hle
      rcases lt_trichotomy b.idx a.idx with hlt | heq | hgt
      · exact Or.inr (Or.inl hlt)
      · have heq' : b.idx = a.idx := heq
        rw [heq'] at hle
        rcases eq_or_lt_of_le (by omega : b.val.1 ≤ a.val.1) with hveq | hvlt
        · exact Or.inl (DisjointCyclicNil.ext heq'.symm (Fin.ext hveq.symm))
        · exact Or.inr (Or.inr ⟨heq'.symm, hvlt⟩)
      · have h1 : a.idx.1 + 1 ≤ b.idx.1 := hgt
        nlinarith
    · rintro (rfl | hlt | ⟨heq, hv⟩)
      · exact le_rfl
      · have h1 : b.idx.1 + 1 ≤ a.idx.1 := hlt
        nlinarith
      · rw [heq]; omega
  rw [hlex, greenJLE_iff_eq_or_exists_add]
  constructor
  · rintro (rfl | ⟨c, hc⟩)
    · exact Or.inl rfl
    · rcases lt_trichotomy b.idx c.idx with hlt | heq | hgt
      · rw [disjointCyclicNil_add_of_lt hlt] at hc; subst hc; exact Or.inr (Or.inl hlt)
      · rw [disjointCyclicNil_add_same heq] at hc
        have hidx := congrArg DisjointCyclicNil.idx hc
        dsimp only at hidx
        have hval : min (b.val.1 + c.val.1 + 1) ((n : ℕ) - 1) = a.val.1 :=
          congrArg (fun x ↦ x.val.1) hc
        rcases eq_or_lt_of_le (by have := a.val.isLt; have := b.val.isLt; omega : b.val.1 ≤ a.val.1)
          with hveq | hvlt
        · exact Or.inl (DisjointCyclicNil.ext hidx.symm (Fin.ext hveq.symm))
        · exact Or.inr (Or.inr ⟨hidx.symm, hvlt⟩)
      · rw [add_comm, disjointCyclicNil_add_of_lt hgt] at hc; exact Or.inl hc.symm
  · rintro (rfl | hlt | ⟨heq, hv⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨a, disjointCyclicNil_add_of_lt hlt⟩
    · let d : DisjointCyclicNil t n :=
        ⟨b.idx, ⟨a.val.1 - b.val.1 - 1, by have := a.val.isLt; omega⟩⟩
      refine Or.inr ⟨d, ?_⟩
      change disjointCyclicNilAdd b d = a
      rw [@disjointCyclicNilAdd_eq t n b d rfl]
      exact DisjointCyclicNil.ext heq.symm (Fin.ext (by dsimp only [d]; have := a.val.isLt; omega))

private lemma greenH_disjointCyclicNil_iff {t : ℕ} {n : ℕ+}
    {a b : DisjointCyclicNil t n} :
    Semigroup.GreenH (Multiplicative.ofAdd a) (Multiplicative.ofAdd b) ↔ a = b := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ Semigroup.GreenH.refl _⟩
  have h1 := greenJLE_disjointCyclicNil_iff.mp (greenJ_ofAdd_iff_greenH.mpr h).1
  have h2 := greenJLE_disjointCyclicNil_iff.mp (greenJ_ofAdd_iff_greenH.mpr h).2
  have ha := a.val.isLt; have hb := b.val.isLt
  have hval : a.val.1 = b.val.1 := by
    have hm1 : (a.idx.1 * (n : ℕ) + a.val.1) % (n : ℕ) = a.val.1 := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]
    have hm2 : (b.idx.1 * (n : ℕ) + b.val.1) % (n : ℕ) = b.val.1 := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]
    rw [← hm1, ← hm2, Nat.le_antisymm h2 h1]
  have hidx : a.idx.1 = b.idx.1 := by nlinarith [Nat.le_antisymm h2 h1, n.pos]
  exact DisjointCyclicNil.ext (Fin.ext hidx) (Fin.ext hval)

private lemma idealChainDepth_disjointCyclicNil (t : ℕ) (n : ℕ+) (a : DisjointCyclicNil t n) :
    idealChainDepth (DisjointCyclicNil t n) a = a.idx.1 * (n : ℕ) + a.val.1 := by
  let r : DisjointCyclicNil t n → ℕ := fun x ↦ x.idx.1 * (n : ℕ) + x.val.1
  have hstep : ∀ x y : DisjointCyclicNil t n,
      (Semigroup.GreenJLE (Multiplicative.ofAdd x) (Multiplicative.ofAdd y) ∧
        ¬ Semigroup.GreenH (Multiplicative.ofAdd x) (Multiplicative.ofAdd y)) ↔ r y < r x := by
    intro x y; rw [greenJLE_disjointCyclicNil_iff, greenH_disjointCyclicNil_iff]
    constructor
    · rintro ⟨hle, hne⟩
      refine lt_of_le_of_ne hle fun hEq ↦ hne ?_
      exact greenH_disjointCyclicNil_iff.mp (greenJ_ofAdd_iff_greenH.mp
        ⟨greenJLE_disjointCyclicNil_iff.mpr hle, greenJLE_disjointCyclicNil_iff.mpr hEq.symm.le⟩)
    · intro hlt; refine ⟨hlt.le, fun heq ↦ by subst heq; exact lt_irrefl _ hlt⟩
  refine le_antisymm ?_ ?_
  · rw [idealChainDepth_def]; refine iSup₂_le fun ℓ ⟨f, hf0, hf⟩ ↦ ?_
    rw [← Nat.cast_mul, ← Nat.cast_add, ENat.natCast_le_natCast]
    have hdec : ∀ k : ℕ, (hk : k ≤ ℓ) →
        r (f ⟨k, Nat.lt_succ_of_le hk⟩) + k ≤ r a := fun k hk ↦ by
      induction k with
      | zero => simp [hf0]
      | succ k ih =>
        have hk' := ih (Nat.le_of_succ_le hk)
        have hlt := (hstep (f ⟨k, by omega⟩) (f ⟨k + 1, by omega⟩)).mp (hf ⟨k, by omega⟩)
        change r (f ⟨k + 1, _⟩) < r (f ⟨k, _⟩) at hlt; omega
    exact le_trans (Nat.le_add_left ℓ _) (hdec ℓ le_rfl)
  · rcases eq_or_lt_of_le (Nat.zero_le t) with rfl | ht_pos
    · exact a.idx.elim0
    · let f : Fin (r a + 1) → DisjointCyclicNil t n := fun k ↦
        let m := r a - k.1
        ⟨⟨m / (n : ℕ), Nat.div_lt_of_lt_mul (by
            have := a.idx.isLt; have := a.val.isLt
            calc m ≤ r a := Nat.sub_le _ _
              _ < (n : ℕ) * t := by dsimp only [r]; nlinarith)⟩,
         ⟨m % (n : ℕ), Nat.mod_lt _ n.pos⟩⟩
      have hf0 : f 0 = a := by
        apply DisjointCyclicNil.ext <;> apply Fin.ext
        · change (r a - 0) / (n : ℕ) = a.idx.1
          rw [Nat.sub_zero]; dsimp only [r]
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ n.pos, Nat.div_eq_of_lt a.val.isLt,
            Nat.zero_add]
        · change (r a - 0) % (n : ℕ) = a.val.1
          rw [Nat.sub_zero]; dsimp only [r]
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt a.val.isLt]
      have hrf : ∀ k : Fin (r a + 1), r (f k) = r a - k.1 := fun k ↦ by
        dsimp only [r, f]; exact Nat.div_add_mod' (r a - k.1) (n : ℕ)
      rw [← Nat.cast_mul, ← Nat.cast_add]
      refine le_idealChainDepth_of_chain f hf0 fun i ↦ (hstep _ _).mpr ?_
      rw [hrf i.castSucc, hrf i.succ, Fin.val_castSucc, Fin.val_succ]
      have := i.isLt; dsimp only [r]; omega

private lemma epsilon_disjointCyclicNil (t : ℕ) (n : ℕ+) (a : DisjointCyclicNil t n) :
    epsilon (isPeriodic_disjointCyclicNil t n) a = if a.val.1 = (n : ℕ) - 1 then 0 else 1 := by
  split_ifs with hv
  · refine epsilon_eq_zero_of_isIdempotentElem (isPeriodic_disjointCyclicNil t n) ?_
    change a + a = a
    rw [disjointCyclicNil_add_same rfl]
    exact DisjointCyclicNil.ext rfl (Fin.ext (by dsimp only; omega))
  · have hne : epsilon (isPeriodic_disjointCyclicNil t n) a ≠ 0 := fun h0 ↦ by
      rw [epsilon_eq_zero_iff_isSubgroupSet_greenHClass] at h0
      obtain ⟨e, he_mem, he_idem⟩ := ((Semigroup.isSubgroupSet_greenHClass_tfae _).out 4 1).mp h0
      have hea : Multiplicative.toAdd e = a := greenH_disjointCyclicNil_iff.mp he_mem
      have haa : a + a = a := by rw [← hea]; exact he_idem.eq
      rw [disjointCyclicNil_add_same rfl] at haa
      have hval := congrArg (fun x : DisjointCyclicNil t n ↦ x.val.1) haa
      dsimp only at hval; have := a.val.isLt; omega
    have := epsilon_le_one (isPeriodic_disjointCyclicNil t n) a; omega

private lemma disjointCyclicNil_same_idx_finsetSum {t m : ℕ} {n : ℕ+}
    (J : Finset (Fin m)) (hJ : J.Nonempty) (b : Fin m → DisjointCyclicNil t n)
    (c : Fin t) (hc : ∀ j ∈ J, (b j).idx = c) :
    (finsetSum J hJ b).idx = c ∧
      min (J.card - 1) ((n : ℕ) - 1) ≤ (finsetSum J hJ b).val.1 := by
  induction hJ using Finset.Nonempty.cons_induction with
  | singleton j =>
    rw [finsetSum_singleton, Finset.card_singleton, Nat.sub_self, min_eq_left (Nat.zero_le _)]
    exact ⟨hc j (Finset.mem_singleton_self j), Nat.zero_le _⟩
  | cons j s hj hs ih =>
    have hcons : finsetSum (Finset.cons j s hj) (Finset.cons_nonempty hj) b =
        b j + finsetSum s hs b := by
      apply Multiplicative.ofAdd.injective; apply WithOne.coe_inj.mp
      rw [coe_finsetSum, Finset.prod_cons, ← coe_finsetSum s hs b, ← WithOne.coe_mul]; rfl
    obtain ⟨hs_idx, hs_val⟩ := ih fun i hi ↦ hc i (Finset.mem_cons_of_mem hi)
    have hj_idx : (b j).idx = c := hc j (Finset.mem_cons_self j s)
    rw [hcons, disjointCyclicNil_add_same (hj_idx.trans hs_idx.symm), Finset.card_cons]
    refine ⟨hj_idx, ?_⟩
    have hs_pos : 0 < s.card := hs.card_pos
    change min (s.card + 1 - 1) ((n : ℕ) - 1) ≤
      min ((b j).val.1 + (finsetSum s hs b).val.1 + 1) ((n : ℕ) - 1)
    omega

private lemma le_idx_finsetSum_of_mem {t m : ℕ} {n : ℕ+}
    (I : Finset (Fin m)) (hI : I.Nonempty) (b : Fin m → DisjointCyclicNil t n)
    {j₀ : Fin m} (hj₀ : j₀ ∈ I) :
    (b j₀).idx ≤ (finsetSum I hI b).idx := by
  induction hI using Finset.Nonempty.cons_induction with
  | singleton a =>
    rw [Finset.mem_singleton] at hj₀; subst hj₀
    rw [finsetSum_singleton]
  | cons a s ha hs ih =>
    have hcons : finsetSum (Finset.cons a s ha) (Finset.cons_nonempty ha) b =
        b a + finsetSum s hs b := by
      apply Multiplicative.ofAdd.injective; apply WithOne.coe_inj.mp
      rw [coe_finsetSum, Finset.prod_cons, ← coe_finsetSum s hs b, ← WithOne.coe_mul]; rfl
    rw [hcons]
    change (b j₀).idx ≤ (disjointCyclicNilAdd (b a) (finsetSum s hs b)).idx
    have ha_le_sum : (b a).idx ≤ (disjointCyclicNilAdd (b a) (finsetSum s hs b)).idx := by
      dsimp only [disjointCyclicNilAdd]; split_ifs with hlt
      · exact hlt.le
      · exact le_rfl
      · exact le_rfl
    have hs_le_sum :
        (finsetSum s hs b).idx ≤ (disjointCyclicNilAdd (b a) (finsetSum s hs b)).idx := by
      dsimp only [disjointCyclicNilAdd]; split_ifs with hlt hgt
      · exact le_rfl
      · exact hgt.le
      · exact (le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)).symm.le
    rcases Finset.mem_cons.mp hj₀ with rfl | hj₀_s
    · exact ha_le_sum
    · exact (ih hj₀_s).trans hs_le_sum

/-- **Separating example against the $\psi(a) + 1$ formula**: for $t \ge 2$ and $n > 1$, the union
$S = \bigsqcup_{i=1}^t \langle x_i \rangle$ of $t$ cyclic nilsemigroups of order $n$ over any
algebraically closed field $K$ of characteristic $0$ satisfies
$d(S, K) \le \max_{a \in S} (\varepsilon_a D_{\bar{a}}(S/\mathcal{H}) + d(\Gamma(H_a), K)) \le n
< tn - 1 = \max_{a \in S} (\varepsilon_a (\psi(a) + 1) + d(\Gamma(H_a), K)) < \infty$. -/
theorem exam_one_counterexample {t : ℕ} {n : ℕ+} (ht : 2 ≤ t) (hn : 1 < (n : ℕ))
    (K : Type*) [Field K] [IsAlgClosed K] [CharZero K] :
    let S := DisjointCyclicNil t n
    let hP := isPeriodic_disjointCyclicNil t n
    IsSplittingField S hP K ∧
      (∀ a : S, finSchutzenbergerInv S K hP a = 0) ∧
      (∀ a : S, relDavenportConstant (greenHAddCon S).Quotient (greenHAddConMk S a) ≤ (n : ℕ)) ∧
      Finset.univ.sup (fun a : S ↦ epsilon hP a *
          ENat.toNat (relDavenportConstant (greenHAddCon S).Quotient (greenHAddConMk S a)) +
          finSchutzenbergerInv S K hP a) ≤ (n : ℕ) ∧
      Finset.univ.sup (fun a : S ↦
          epsilon hP a * (finIdealChainDepth S a + 1) + finSchutzenbergerInv S K hP a) =
        t * (n : ℕ) - 1 ∧
      algZeroSumConst S K hP ≤ (n : ℕ) ∧
      algZeroSumConst S K hP < Finset.univ.sup (fun a : S ↦
        epsilon hP a * (finIdealChainDepth S a + 1) + finSchutzenbergerInv S K hP a) := by
  let S := DisjointCyclicNil t n
  let hP := isPeriodic_disjointCyclicNil t n
  have hSplit : IsSplittingField S hP K := isSplittingField_of_isAlgClosed_charZero hP
  have hsch0 : ∀ a : S, finSchutzenbergerInv S K hP a = 0 := fun a ↦ by
    by_cases hSt : (stabIn S (Multiplicative.toAdd ''
        Semigroup.greenHClass (Multiplicative.ofAdd a))).Nonempty
    · rw [finSchutzenbergerInv_of_stabIn_nonempty S K hP hSt]
      have : Subsingleton (Semigroup.greenHClass (Multiplicative.ofAdd a)) :=
        ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ Subtype.ext (congrArg Multiplicative.ofAdd
          (greenH_disjointCyclicNil_iff.mp (hu.trans hv.symm)))⟩
      have : Subsingleton (Additive (Semigroup.SchutzenbergerGroup (Multiplicative.ofAdd a))) :=
        ⟨fun g₁ g₂ ↦ Additive.toMul.injective (Semigroup.schutzenbergerGroup_apply_injective
          ⟨Multiplicative.ofAdd a, Semigroup.mem_greenHClass_self _⟩ (Subsingleton.elim _ _))⟩
      rw [AddCommGroup.algZeroSumConst_def,
        le_antisymm (AddCommGroup.enatAlgZeroSumConst_le_iff.mpr fun g hg ↦
          hg.ne_zero 0 (Subsingleton.elim _ 0)) zero_le]
      rfl
    · exact finSchutzenbergerInv_of_not_stabIn_nonempty S K hP hSt
  have hrel : ∀ a : S,
      relDavenportConstant (greenHAddCon S).Quotient (greenHAddConMk S a) ≤ (n : ℕ) := by
    intro a; rw [relDavenportConstant_def]; refine sSup_le ?_
    rintro d ⟨m, rfl, rfl | ⟨hm_pos, T, hT_irred, _⟩⟩
    · exact zero_le
    · rw [Nat.cast_le]; by_contra! hmn
      have hm2 : 2 ≤ m := by omega
      choose b hb using fun i : Fin m ↦ greenHAddConMk_surjective S (T i)
      obtain ⟨j₀, _, hj₀_max⟩ := Finset.exists_max_image Finset.univ (fun j : Fin m ↦ (b j).idx)
        (univ_nonempty_of_pos hm_pos)
      by_cases hall_eq : ∀ i : Fin m, (b i).idx = (b j₀).idx
      · let I : Finset (Fin m) := Finset.univ.erase ⟨0, hm_pos⟩
        have hI_ne : I.Nonempty := by
          have : 1 < (Finset.univ : Finset (Fin m)).card := by rw [Finset.card_fin]; omega
          obtain ⟨j, hj⟩ := Finset.card_pos.mp
            (by rw [Finset.card_erase_of_mem (Finset.mem_univ (⟨0, hm_pos⟩ : Fin m))]; omega)
          exact ⟨j, hj⟩
        have hI_card : I.card = m - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
        obtain ⟨hI_idx, hI_val⟩ := disjointCyclicNil_same_idx_finsetSum I hI_ne b (b j₀).idx
          fun j _ ↦ hall_eq j
        obtain ⟨hU_idx, hU_val⟩ := disjointCyclicNil_same_idx_finsetSum Finset.univ
          (univ_nonempty_of_pos hm_pos) b (b j₀).idx fun j _ ↦ hall_eq j
        have hsum_eq : finsetSum I hI_ne b =
            finsetSum Finset.univ (univ_nonempty_of_pos hm_pos) b := by
          apply DisjointCyclicNil.ext (hI_idx.trans hU_idx.symm); apply Fin.ext
          have h1 : (finsetSum I hI_ne b).val.1 = (n : ℕ) - 1 := by
            have := (finsetSum I hI_ne b).val.isLt; omega
          have h2 :
              (finsetSum Finset.univ (univ_nonempty_of_pos hm_pos) b).val.1 = (n : ℕ) - 1 := by
            have := (finsetSum Finset.univ (univ_nonempty_of_pos hm_pos) b).val.isLt
            rw [Finset.card_fin] at hU_val; omega
          exact h1.trans h2.symm
        apply hT_irred
        refine ⟨hm_pos, Or.inl ?_⟩
        refine ⟨I, hI_ne, fun hu ↦ Finset.notMem_erase (⟨0, hm_pos⟩ : Fin m) Finset.univ
          ((Finset.ext_iff.mp hu ⟨0, hm_pos⟩).mpr (Finset.mem_univ _)), ?_⟩
        have hmap : ∀ (J : Finset (Fin m)) (hJ : J.Nonempty),
            finsetSum J hJ T = greenHAddConMk S (finsetSum J hJ b) := fun J hJ ↦ by
          rw [AddCommSemigroup.map_finsetSum]; exact finsetSum_congr _ _ rfl fun j _ ↦ (hb j).symm
        rw [hmap I hI_ne, hmap Finset.univ (univ_nonempty_of_pos hm_pos), hsum_eq]
      · push Not at hall_eq; obtain ⟨k, hk_ne⟩ := hall_eq
        have hk_lt : (b k).idx < (b j₀).idx :=
          lt_of_le_of_ne (hj₀_max k (Finset.mem_univ k)) hk_ne
        let I : Finset (Fin m) := Finset.univ.erase k
        have hk_ne_j₀ : j₀ ≠ k := fun heq ↦ hk_lt.ne (heq ▸ rfl)
        have hI_ne : I.Nonempty := ⟨j₀, Finset.mem_erase.mpr ⟨hk_ne_j₀, Finset.mem_univ j₀⟩⟩
        have hsum_eq :
            finsetSum Finset.univ (univ_nonempty_of_pos hm_pos) b = finsetSum I hI_ne b := by
          have hunion := Finset.insert_erase (Finset.mem_univ k)
          rw [finsetSum_congr _ (Finset.insert_nonempty k I) hunion.symm fun _ _ ↦ rfl,
            finsetSum_insert hI_ne (Finset.notMem_erase k Finset.univ)]
          exact disjointCyclicNil_add_of_lt (lt_of_lt_of_le hk_lt
            (le_idx_finsetSum_of_mem I hI_ne b
              (Finset.mem_erase.mpr ⟨hk_ne_j₀, Finset.mem_univ j₀⟩)))
        apply hT_irred
        refine ⟨hm_pos, Or.inl ?_⟩
        refine ⟨I, hI_ne, fun hu ↦ Finset.notMem_erase k Finset.univ
          ((Finset.ext_iff.mp hu k).mpr (Finset.mem_univ k)), ?_⟩
        have hmap : ∀ (J : Finset (Fin m)) (hJ : J.Nonempty),
            finsetSum J hJ T = greenHAddConMk S (finsetSum J hJ b) := fun J hJ ↦ by
          rw [AddCommSemigroup.map_finsetSum]; exact finsetSum_congr _ _ rfl fun j _ ↦ (hb j).symm
        rw [hmap I hI_ne, hmap Finset.univ (univ_nonempty_of_pos hm_pos), hsum_eq]
  have hsup_rel : Finset.univ.sup (fun a : S ↦ epsilon hP a *
        ENat.toNat (relDavenportConstant (greenHAddCon S).Quotient (greenHAddConMk S a)) +
        finSchutzenbergerInv S K hP a) ≤ (n : ℕ) := by
    refine Finset.sup_le fun a _ ↦ ?_
    rw [hsch0 a, add_zero]
    exact (Nat.mul_le_mul_right _ (epsilon_le_one hP a)).trans
      (by rw [one_mul]; exact ENat.toNat_le_of_le_natCast (hrel a))
  have hsup_psi : Finset.univ.sup (fun a : S ↦
      epsilon hP a * (finIdealChainDepth S a + 1) + finSchutzenbergerInv S K hP a) =
      t * (n : ℕ) - 1 := by
    refine le_antisymm (Finset.sup_le fun a _ ↦ ?_) ?_
    · rw [hsch0 a, add_zero, epsilon_disjointCyclicNil]
      split_ifs with hv
      · simp
      · rw [one_mul, finIdealChainDepth_def, idealChainDepth_disjointCyclicNil, ← Nat.cast_mul,
          ← Nat.cast_add, ENat.toNat_natCast]
        have ha_lt := a.idx.isLt; have hv_lt := a.val.isLt
        have : a.idx.1 ≤ t - 1 := by omega
        have : a.val.1 ≤ (n : ℕ) - 2 := by omega
        nlinarith [Nat.sub_add_cancel (by omega : 1 ≤ t),
          Nat.sub_add_cancel (by omega : 2 ≤ (n : ℕ)),
          Nat.sub_add_cancel (by nlinarith : 1 ≤ t * (n : ℕ))]
    · let a₀ : S := ⟨⟨t - 1, by omega⟩, ⟨(n : ℕ) - 2, by omega⟩⟩
      refine le_trans ?_ (Finset.le_sup (Finset.mem_univ a₀))
      rw [hsch0 a₀, add_zero, epsilon_disjointCyclicNil,
        ite_eq_right_iff.mpr (fun h ↦ by dsimp only [a₀] at h; omega),
        one_mul, finIdealChainDepth_def, idealChainDepth_disjointCyclicNil, ← Nat.cast_mul,
        ← Nat.cast_add, ENat.toNat_natCast]
      dsimp only [a₀]
      nlinarith [Nat.sub_add_cancel (by omega : 1 ≤ t), Nat.sub_add_cancel (by omega : 2 ≤ (n : ℕ)),
        Nat.sub_add_cancel (by nlinarith : 1 ≤ t * (n : ℕ))]
  obtain ⟨_, _, ⟨_, halg_le, _⟩⟩ := finite_enatAlgZeroSumConst_lt_top_and_bounds (Or.inl hSplit)
  have halg_n : algZeroSumConst S K hP ≤ (n : ℕ) := halg_le.trans hsup_rel
  have hlt : algZeroSumConst S K hP < Finset.univ.sup (fun a : S ↦
      epsilon hP a * (finIdealChainDepth S a + 1) + finSchutzenbergerInv S K hP a) := by
    rw [hsup_psi]; nlinarith [Nat.sub_add_cancel (by nlinarith : 1 ≤ t * (n : ℕ))]
  exact ⟨hSplit, hsch0, hrel, hsup_rel, hsup_psi, halg_n, hlt⟩

end NilsemigroupUnionExample

end Papers.arxiv_2509_18724

end
