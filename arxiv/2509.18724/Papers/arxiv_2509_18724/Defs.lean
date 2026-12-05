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

public import PaperLib.Combinatorics.Additive.AlgebraicZeroSum
public import PaperLib.Combinatorics.Additive.SemigroupZeroSum

/-!
# Semigroup Ring Algebraic Zero-Sum Invariants

Section 2 definitions and idempotent-sum lemmas of Guoqing Wang, "Semigroup rings and algebraically
independent sequences with respect to idempotents in commutative semigroups"
(`arXiv:2509.18724v1`).

## Main declarations

* `Papers.arxiv_2509_18724.finsetProd`, `Papers.arxiv_2509_18724.IsAlgZeroSumFree`,
  `Papers.arxiv_2509_18724.enatAlgZeroSumConst`, `Papers.arxiv_2509_18724.algZeroSumConst`,
  `Papers.arxiv_2509_18724.enatAlgZeroSumConst_eq_addCommGroup`,
  `Papers.arxiv_2509_18724.algZeroSumConst_eq_addCommGroup`,
  `Papers.arxiv_2509_18724.enatAlgZeroSumConst_eq_zero_of_forall_isIdempotentElem`:
  non-unital finitary products, algebraically zero-sum-free sequences in periodic commutative
  semigroups, extended and finite semigroup-ring algebraic zero-sum constants $d(S, R)$, group
  specialization, and band vanishing.
* `Papers.arxiv_2509_18724.idemp_finsetSum`: distribution of the monogenic idempotent operator
  $e(\sum s_i) = \sum e(s_i)$ across nonempty finitary sums.
* `Papers.arxiv_2509_18724.epsilon`, `Papers.arxiv_2509_18724.idealChainDepth`,
  `Papers.arxiv_2509_18724.finIdealChainDepth`, `Papers.arxiv_2509_18724.maxIdealChainDepth`,
  `Papers.arxiv_2509_18724.finMaxIdealChainDepth`: group-cyclic indicator $\varepsilon_a$ and
  principal-ideal chain depths $\psi(a)$ and $\Psi(S)$.
* `Papers.arxiv_2509_18724.stabInSchutzenbergerAddHom`,
  `Papers.arxiv_2509_18724.schutzenbergerAddSubsemigroup`,
  `Papers.arxiv_2509_18724.schutzenbergerInv`,
  `Papers.arxiv_2509_18724.finSchutzenbergerInv`: canonical homomorphism
  $\pi_a : \mathrm{St}(H_a) \to \Gamma(H_a)$ and the Schützenberger zero-sum invariant
  $d(\Gamma(H_a), R)$.
* `Papers.arxiv_2509_18724.IsSplittingField`, `Papers.arxiv_2509_18724.genIdempComplexity`,
  `Papers.arxiv_2509_18724.IsElementarySemigroup`: splitting fields of finite commutative
  semigroups, the generating idempotent complexity $\Lambda(S)$, and elementary semigroups.

## Source correspondence

`Semigroupring.tex` (`arXiv:2509.18724v1`):
, , and Section 2 invariants.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2509_18724

open AddCommSemigroup

private lemma univ_nonempty_of_pos {n : ℕ} (h : 0 < n) :
    (Finset.univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, h⟩⟩

private lemma finset_prod_coe_ne_one {ι M : Type*} [CommSemigroup M] (I : Finset ι)
    (hI : I.Nonempty) (f : ι → M) : ∏ i ∈ I, (WithOne.coe (f i) : WithOne M) ≠ 1 := by
  classical
  obtain ⟨a, ha⟩ := hI; rw [← Finset.mul_prod_erase I _ ha]
  cases ∏ i ∈ I.erase a, (WithOne.coe (f i) : WithOne M) with
  | one => rw [mul_one]; exact WithOne.coe_ne_one
  | coe y => rw [← WithOne.coe_mul]; exact WithOne.coe_ne_one

section MapAndSubsemigroup
variable {S T : Type*} [AddSemigroup S] [AddSemigroup T]

/-- Every additive subsemigroup of a periodic additive semigroup is periodic. -/
theorem isPeriodic_addSubsemigroup
    (hP : Semigroup.IsPeriodic (Multiplicative S)) (W : AddSubsemigroup S) :
    Semigroup.IsPeriodic (Multiplicative ↥W) := by
  have hiff : Semigroup.IsPeriodic (Multiplicative S) ↔
      ∀ x : Multiplicative S, ∃ m r : ℕ+, Semigroup.ppow x m = Semigroup.ppow x (m + r) :=
    Semigroup.isPeriodic_tfae.out 1 2
  have hiffW : Semigroup.IsPeriodic (Multiplicative ↥W) ↔
      ∀ x : Multiplicative ↥W, ∃ m r : ℕ+, Semigroup.ppow x m = Semigroup.ppow x (m + r) :=
    Semigroup.isPeriodic_tfae.out 1 2
  let incl : Multiplicative ↥W →ₙ* Multiplicative S :=
    ⟨fun t ↦ Multiplicative.ofAdd (Multiplicative.toAdd t).1, fun _ _ ↦ rfl⟩
  refine hiffW.mpr fun x ↦ ?_
  obtain ⟨m, r, hmr⟩ := hiff.mp hP (incl x)
  refine ⟨m, r, Multiplicative.toAdd.injective (Subtype.ext (congrArg Multiplicative.toAdd ?_))⟩
  calc incl (Semigroup.ppow x m) = Semigroup.ppow (incl x) m := Semigroup.map_ppow incl x m
    _ = Semigroup.ppow (incl x) (m + r) := hmr
    _ = incl (Semigroup.ppow x (m + r)) := (Semigroup.map_ppow incl x (m + r)).symm

@[simp] theorem coe_posNsmul_addSubsemigroup (W : AddSubsemigroup S) (n : ℕ+) (x : ↥W) :
    ((AddSemigroup.posNsmul n x : ↥W) : S) = AddSemigroup.posNsmul n (x : S) :=
  AddSemigroup.map_posNsmul ({ toFun := Subtype.val, map_add' := fun _ _ ↦ rfl } : ↥W →ₙ+ S) n x

/-- Coercion of `AddSemigroup.idemp` from an additive subsemigroup agrees with the ambient
idempotent. -/
theorem coe_idemp_addSubsemigroup (hP : Semigroup.IsPeriodic (Multiplicative S))
    (W : AddSubsemigroup S) (x : ↥W) :
    ((AddSemigroup.idemp (isPeriodic_addSubsemigroup hP W) x : ↥W) : S) =
      AddSemigroup.idemp hP (x : S) := by
  refine AddSemigroup.idemp_unique hP
    (m := AddSemigroup.idempExp (isPeriodic_addSubsemigroup hP W) x) ?_ ?_
  · rw [← coe_posNsmul_addSubsemigroup,
      ← AddSemigroup.idemp_def (isPeriodic_addSubsemigroup hP W) x]
  · exact congrArg Subtype.val (AddSemigroup.idemp_add_self (isPeriodic_addSubsemigroup hP W) x)

/-- Additive semigroup homomorphisms preserve `AddSemigroup.idemp`. -/
theorem map_idemp (φ : S →ₙ+ T) (hPS : Semigroup.IsPeriodic (Multiplicative S))
    (hPT : Semigroup.IsPeriodic (Multiplicative T)) (x : S) :
    φ (AddSemigroup.idemp hPS x) = AddSemigroup.idemp hPT (φ x) := by
  refine AddSemigroup.idemp_unique hPT (m := AddSemigroup.idempExp hPS x)
    (AddSemigroup.map_posNsmul φ (AddSemigroup.idempExp hPS x) x).symm ?_
  change φ (AddSemigroup.idemp hPS x) + φ (AddSemigroup.idemp hPS x) = φ (AddSemigroup.idemp hPS x)
  rw [← map_add, AddSemigroup.idemp_add_self]
end MapAndSubsemigroup

section FinsetProd
/-- Product over a nonempty `Finset ι` in a non-unital commutative semiring `A`. -/
@[no_expose] def finsetProd {ι A : Type*} [NonUnitalCommSemiring A] (I : Finset ι) (hI : I.Nonempty)
    (f : ι → A) : A := WithOne.unone (finset_prod_coe_ne_one I hI f)
private lemma finsetProd_def {ι A : Type*} [NonUnitalCommSemiring A] (I : Finset ι)
    (hI : I.Nonempty) (f : ι → A) :
    finsetProd I hI f = WithOne.unone (finset_prod_coe_ne_one I hI f) := rfl
/-- Characterization of `finsetProd` in `WithOne A`. -/
theorem coe_finsetProd {ι A : Type*} [NonUnitalCommSemiring A] (I : Finset ι) (hI : I.Nonempty)
    (f : ι → A) :
    (WithOne.coe (finsetProd I hI f) : WithOne A) = ∏ i ∈ I, (WithOne.coe (f i) : WithOne A) :=
  WithOne.coe_unone _
private lemma finsetProd_eq_of_coe_eq {ι A : Type*} [NonUnitalCommSemiring A] {I : Finset ι}
    {hI : I.Nonempty} {f : ι → A} {a : A}
    (h : (∏ i ∈ I, (WithOne.coe (f i) : WithOne A)) = WithOne.coe a) :
    finsetProd I hI f = a := WithOne.coe_inj.mp ((coe_finsetProd I hI f).trans h)
@[simp, grind =] theorem finsetProd_singleton {ι A : Type*} [NonUnitalCommSemiring A] (a : ι)
    (f : ι → A) : finsetProd {a} (Finset.singleton_nonempty a) f = f a :=
  finsetProd_eq_of_coe_eq (Finset.prod_singleton _ a)
@[simp] theorem finsetProd_insert {ι A : Type*} [NonUnitalCommSemiring A] [DecidableEq ι] {a : ι}
    {I : Finset ι} (hI : I.Nonempty) (ha : a ∉ I) (f : ι → A) :
    finsetProd (insert a I) (Finset.insert_nonempty a I) f = f a * finsetProd I hI f :=
  finsetProd_eq_of_coe_eq (by
    rw [Finset.prod_insert ha, ← coe_finsetProd I hI f, ← WithOne.coe_mul])
@[simp] theorem finsetProd_disjUnion {ι A : Type*} [NonUnitalCommSemiring A] {I J : Finset ι}
    (hI : I.Nonempty) (hJ : J.Nonempty) (hIJ : Disjoint I J) (f : ι → A) :
    finsetProd (I.disjUnion J hIJ) (hI.mono fun _ hx ↦ Finset.mem_disjUnion.mpr (Or.inl hx)) f =
      finsetProd I hI f * finsetProd J hJ f := finsetProd_eq_of_coe_eq
  (by rw [Finset.prod_disjUnion hIJ, ← coe_finsetProd I hI f, ← coe_finsetProd J hJ f,
    ← WithOne.coe_mul])
/-- Disjoint-union formula for `finsetProd`. -/
theorem finsetProd_union_of_disjoint {ι A : Type*} [NonUnitalCommSemiring A] [DecidableEq ι]
    {I J : Finset ι} (hI : I.Nonempty) (hJ : J.Nonempty) (hIJ : Disjoint I J) (f : ι → A) :
    finsetProd (I ∪ J) (hI.mono Finset.subset_union_left) f =
      finsetProd I hI f * finsetProd J hJ f := finsetProd_eq_of_coe_eq
  (by rw [Finset.prod_union hIJ, ← coe_finsetProd I hI f, ← coe_finsetProd J hJ f,
    ← WithOne.coe_mul])
@[simp] theorem finsetProd_map {ι κ A : Type*} [NonUnitalCommSemiring A] {I : Finset ι}
    (hI : I.Nonempty) (e : ι ↪ κ) (f : κ → A) :
    finsetProd (I.map e) (Finset.map_nonempty.mpr hI) f = finsetProd I hI (f ∘ e) :=
  finsetProd_eq_of_coe_eq (by rw [Finset.prod_map]; exact (coe_finsetProd I hI (f ∘ e)).symm)
/-- Congruence for `finsetProd`. -/
theorem finsetProd_congr {ι A : Type*} [NonUnitalCommSemiring A] {I J : Finset ι}
    (hI : I.Nonempty) (hJ : J.Nonempty) (hIJ : I = J) {f g : ι → A}
    (hfg : ∀ i ∈ I, f i = g i) : finsetProd I hI f = finsetProd J hJ g := by
  subst hIJ; refine finsetProd_eq_of_coe_eq ?_
  calc (∏ i ∈ I, (WithOne.coe (f i) : WithOne A))
      = ∏ i ∈ I, (WithOne.coe (g i) : WithOne A) :=
        Finset.prod_congr rfl fun i hi ↦ congrArg WithOne.coe (hfg i hi)
    _ = WithOne.coe (finsetProd I hJ g) := (coe_finsetProd I hJ g).symm
private theorem finsetProd_cons {ι A : Type*} [NonUnitalCommSemiring A] {a : ι} {s : Finset ι}
    (ha : a ∉ s) (hs : s.Nonempty) (f : ι → A) :
    finsetProd (Finset.cons a s ha) (Finset.cons_nonempty ha) f = f a * finsetProd s hs f :=
  finsetProd_eq_of_coe_eq (by rw [Finset.prod_cons, ← coe_finsetProd s hs f, ← WithOne.coe_mul])
/-- A `finsetProd` vanishes whenever one of its factors is `0`. -/
theorem finsetProd_eq_zero {ι A : Type*} [NonUnitalCommSemiring A] {I : Finset ι}
    (hI : I.Nonempty) {f : ι → A} {i : ι} (hi : i ∈ I) (hfi : f i = 0) :
    finsetProd I hI f = 0 := by
  induction hI using Finset.Nonempty.cons_induction with
  | singleton a => rw [Finset.mem_singleton.mp hi] at hfi; simpa using hfi
  | cons a s ha hs ih =>
    rw [finsetProd_cons ha hs]; rcases Finset.mem_cons.mp hi with rfl | his
    · rw [hfi, zero_mul]
    · rw [ih his, mul_zero]
/-- Multiplicative homomorphisms preserve `finsetProd`. -/
theorem map_finsetProd {ι A B F : Type*} [NonUnitalCommSemiring A] [NonUnitalCommSemiring B]
    [FunLike F A B] [MulHomClass F A B] (φ : F) (I : Finset ι) (hI : I.Nonempty) (f : ι → A) :
    φ (finsetProd I hI f) = finsetProd I hI (fun i ↦ φ (f i)) := by
  induction hI using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | cons a s ha hs ih => rw [finsetProd_cons ha hs, map_mul, ih, finsetProd_cons ha hs]
@[simp] theorem finsetProd_eq_prod {ι M : Type*} [CommSemiring M] (I : Finset ι) (hI : I.Nonempty)
    (f : ι → M) : finsetProd I hI f = ∏ i ∈ I, f i := by
  induction hI using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | cons a s ha hs ih => rw [finsetProd_cons ha hs, Finset.prod_cons, ih]
end FinsetProd

section FinsetSumAndIdemp
private theorem finsetSum_cons_aux {ι S : Type*} [AddCommSemigroup S] {a : ι} {s : Finset ι}
    (ha : a ∉ s) (hs : s.Nonempty) (f : ι → S) :
    finsetSum (Finset.cons a s ha) (Finset.cons_nonempty ha) f = f a + finsetSum s hs f := by
  apply Multiplicative.ofAdd.injective; apply WithOne.coe_inj.mp
  rw [coe_finsetSum, Finset.prod_cons, ← coe_finsetSum s hs f, ← WithOne.coe_mul]; rfl
/-- Pointwise additivity of `AddCommSemigroup.finsetSum`. -/
theorem finsetSum_add {ι S : Type*} [AddCommSemigroup S] (I : Finset ι) (hI : I.Nonempty)
    (f g : ι → S) : finsetSum I hI (fun i ↦ f i + g i) = finsetSum I hI f + finsetSum I hI g := by
  induction hI using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | cons a s ha hs ih =>
    rw [finsetSum_cons_aux ha hs, ih, finsetSum_cons_aux ha hs, finsetSum_cons_aux ha hs]; ac_rfl
/-- Idempotent of a nonempty finitary sum equals the finitary sum of idempotents
($e(\sum s_i) = \sum e(s_i)$). -/
theorem idemp_finsetSum {ι S : Type*} [AddCommSemigroup S]
    (hP : Semigroup.IsPeriodic (Multiplicative S)) (I : Finset ι) (hI : I.Nonempty) (f : ι → S) :
    AddSemigroup.idemp hP (finsetSum I hI f) =
      finsetSum I hI (fun i ↦ AddSemigroup.idemp hP (f i)) := by
  induction hI using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | cons a s ha hs ih =>
    rw [finsetSum_cons_aux ha hs, AddSemigroup.idemp_add, ih, finsetSum_cons_aux ha hs]
end FinsetSumAndIdemp

section AlgZeroSumFree
/-- A nonempty sequence `T : Fin n → S` (`0 < n`) in a periodic commutative semigroup `S` is
*algebraically zero-sum-free* over `R` if for all `a : Fin n → {r : R // r ≠ 0}`,
$\prod_{i=0}^{n-1} (X^{T_i} - a_i X^{e(T_i)}) \neq 0$ in $R[S]$. -/
def IsAlgZeroSumFree (R : Type*) [CommRing R] {S : Type*} [AddCommSemigroup S]
    (hP : Semigroup.IsPeriodic (Multiplicative S)) {n : ℕ} (hn : 0 < n) (T : Fin n → S) : Prop :=
  ∀ a : Fin n → {r : R // r ≠ 0},
    finsetProd Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
      (fun i ↦ AddMonoidAlgebra.single (T i) (1 : R) -
        AddMonoidAlgebra.single (AddSemigroup.idemp hP (T i)) (a i).1) ≠ 0
variable {S T : Type*} [AddCommSemigroup S] [AddCommSemigroup T]
lemma isAlgZeroSumFree_def (R : Type*) [CommRing R]
    (hP : Semigroup.IsPeriodic (Multiplicative S)) {n : ℕ} (hn : 0 < n) (g : Fin n → S) :
    IsAlgZeroSumFree R hP hn g =
      ∀ a : Fin n → {r : R // r ≠ 0},
        finsetProd Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
          (fun i ↦ AddMonoidAlgebra.single (g i) (1 : R) -
            AddMonoidAlgebra.single (AddSemigroup.idemp hP (g i)) (a i).1) ≠ 0 := rfl
@[grind =] theorem isAlgZeroSumFree_iff {R : Type*} [CommRing R]
    {hP : Semigroup.IsPeriodic (Multiplicative S)} {n : ℕ} {hn : 0 < n} {g : Fin n → S} :
    IsAlgZeroSumFree R hP hn g ↔
      ∀ a : Fin n → {r : R // r ≠ 0},
        finsetProd Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
          (fun i ↦ AddMonoidAlgebra.single (g i) (1 : R) -
            AddMonoidAlgebra.single (AddSemigroup.idemp hP (g i)) (a i).1) ≠ 0 := Iff.rfl
/-- Negated characterization of `IsAlgZeroSumFree`. -/
theorem not_isAlgZeroSumFree_iff {R : Type*} [CommRing R]
    {hP : Semigroup.IsPeriodic (Multiplicative S)} {n : ℕ} {hn : 0 < n} {g : Fin n → S} :
    ¬ IsAlgZeroSumFree R hP hn g ↔
      ∃ a : Fin n → {r : R // r ≠ 0},
        finsetProd Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
          (fun i ↦ AddMonoidAlgebra.single (g i) (1 : R) -
            AddMonoidAlgebra.single (AddSemigroup.idemp hP (g i)) (a i).1) = 0 := by
  simp only [isAlgZeroSumFree_iff]; push Not; rfl
@[simp] theorem isAlgZeroSumFree_one_iff {R : Type*} [CommRing R] [Nontrivial R]
    {hP : Semigroup.IsPeriodic (Multiplicative S)} {g : Fin 1 → S} :
    IsAlgZeroSumFree R hP Nat.zero_lt_one g ↔ ¬ IsIdempotentElem (Multiplicative.ofAdd (g 0)) := by
  classical rw [isAlgZeroSumFree_iff, ← AddSemigroup.idemp_eq_self_iff hP (g 0)]
  refine ⟨fun hg heq ↦ hg (fun _ ↦ ⟨1, one_ne_zero⟩) ?_, fun hne a hprod ↦ ?_⟩
  · have hu : (Finset.univ : Finset (Fin 1)) = {0} := Finset.univ_unique
    simp only [hu, finsetProd_singleton, heq, sub_self]
  · have hu : (Finset.univ : Finset (Fin 1)) = {0} := Finset.univ_unique
    simp only [hu, finsetProd_singleton] at hprod
    have hcoeff := congrArg (fun x : AddMonoidAlgebra R S ↦ x.coeff (g 0)) hprod
    simp only [AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_single,
      AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, Finsupp.sub_apply] at hcoeff
    rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (Ne.symm hne), sub_zero] at hcoeff
    exact one_ne_zero hcoeff
/-- Precomposing an algebraically zero-sum-free sequence with an injective map (`0 < m`)
preserves algebraic zero-sum-freeness. -/
theorem IsAlgZeroSumFree.comp_injective {R : Type*} [CommRing R]
    {hP : Semigroup.IsPeriodic (Multiplicative S)} {m n : ℕ} (hm : 0 < m) {hn : 0 < n}
    {g : Fin n → S} (hg : IsAlgZeroSumFree R hP hn g) {f : Fin m → Fin n}
    (hf : Function.Injective f) : IsAlgZeroSumFree R hP hm (g ∘ f) := by
  classical intro a hprod
  rcases subsingleton_or_nontrivial R with _ | _
  · exact (a ⟨0, hm⟩).2 (Subsingleton.elim _ 0)
  let a' : Fin n → {r : R // r ≠ 0} := fun i ↦
    if h : ∃ j : Fin m, f j = i then a h.choose else ⟨1, one_ne_zero⟩
  have ha' : ∀ j : Fin m, (a' (f j)).1 = (a j).1 := fun j ↦ by
    dsimp only [a']; split_ifs with h
    · exact congrArg (fun j' ↦ (a j').1) (hf h.choose_spec)
    · exact absurd ⟨j, rfl⟩ h
  apply hg a'
  let s : Finset (Fin n) := Finset.univ.map ⟨f, hf⟩
  have hs_ne : s.Nonempty := Finset.map_nonempty.mpr (univ_nonempty_of_pos hm)
  have hs0 : finsetProd s hs_ne (fun i ↦ AddMonoidAlgebra.single (g i) (1 : R) -
      AddMonoidAlgebra.single (AddSemigroup.idemp hP (g i)) (a' i).1) = 0 := by
    rw [finsetProd_map]
    exact (finsetProd_congr (univ_nonempty_of_pos hm) (univ_nonempty_of_pos hm) rfl
      fun j _ ↦ by simp [ha' j]).trans hprod
  by_cases hsu : s = Finset.univ
  · exact (finsetProd_congr (univ_nonempty_of_pos hn) hs_ne hsu.symm fun _ _ ↦ rfl).trans hs0
  · let t : Finset (Fin n) := Finset.univ \ s
    have ht_ne : t.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hte ↦
      hsu (Finset.eq_univ_of_forall fun i ↦
        (Finset.sdiff_eq_empty_iff_subset.mp hte) (Finset.mem_univ i))
    have hunion : s ∪ t = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ s)
    rw [finsetProd_congr (univ_nonempty_of_pos hn) (hs_ne.mono Finset.subset_union_left)
      hunion.symm (fun _ _ ↦ rfl),
      finsetProd_union_of_disjoint hs_ne ht_ne disjoint_sdiff_self_right, hs0, zero_mul]
/-- No term of an algebraically zero-sum-free sequence over a nontrivial ring is idempotent. -/
theorem IsAlgZeroSumFree.not_isIdempotentElem {R : Type*} [CommRing R] [Nontrivial R]
    {hP : Semigroup.IsPeriodic (Multiplicative S)} {n : ℕ} {hn : 0 < n} {g : Fin n → S}
    (hg : IsAlgZeroSumFree R hP hn g) (i : Fin n) :
    ¬ IsIdempotentElem (Multiplicative.ofAdd (g i)) :=
  isAlgZeroSumFree_one_iff.mp
    (hg.comp_injective Nat.zero_lt_one (f := fun _ : Fin 1 ↦ i) fun x y _ ↦ Subsingleton.elim x y)
/-- Pulling back algebraic zero-sum-freeness along an additive semigroup homomorphism. -/
theorem IsAlgZeroSumFree.of_map {R : Type*} [CommRing R]
    {hPS : Semigroup.IsPeriodic (Multiplicative S)}
    {hPT : Semigroup.IsPeriodic (Multiplicative T)}
    {n : ℕ} {hn : 0 < n} {g : Fin n → S} (φ : S →ₙ+ T)
    (h : IsAlgZeroSumFree R hPT hn (φ ∘ g)) : IsAlgZeroSumFree R hPS hn g := fun a hprod ↦ h a <| by
  have hmap := congrArg (AddMonoidAlgebra.mapDomainNonUnitalRingHom R φ) hprod
  rw [map_zero, map_finsetProd] at hmap
  simpa only [AddMonoidAlgebra.mapDomainNonUnitalRingHom_apply, map_sub,
    AddMonoidAlgebra.mapDomain_single, map_idemp φ hPS hPT,
    Function.comp_apply] using hmap
/-- Pushing forward algebraic zero-sum-freeness along an injective additive semigroup
homomorphism. -/
theorem IsAlgZeroSumFree.map_of_injective {R : Type*} [CommRing R]
    {hPS : Semigroup.IsPeriodic (Multiplicative S)}
    {hPT : Semigroup.IsPeriodic (Multiplicative T)}
    {n : ℕ} {hn : 0 < n} {g : Fin n → S} (hg : IsAlgZeroSumFree R hPS hn g) (φ : S →ₙ+ T)
    (hφ : Function.Injective φ) : IsAlgZeroSumFree R hPT hn (φ ∘ g) := fun a hprod ↦ hg a <| by
  apply AddMonoidAlgebra.mapDomain_injective (R := R) hφ; rw [AddMonoidAlgebra.mapDomain_zero]
  change AddMonoidAlgebra.mapDomainNonUnitalRingHom R φ _ = 0; rw [map_finsetProd]
  simpa only [AddMonoidAlgebra.mapDomainNonUnitalRingHom_apply, map_sub,
    AddMonoidAlgebra.mapDomain_single, map_idemp φ hPS hPT,
    Function.comp_apply] using hprod
/-- Equivalence of algebraic zero-sum-freeness under additive semigroup isomorphisms. -/
theorem isAlgZeroSumFree_addEquiv_comp_iff {R : Type*} [CommRing R]
    {hPS : Semigroup.IsPeriodic (Multiplicative S)}
    {hPT : Semigroup.IsPeriodic (Multiplicative T)}
    (e : S ≃+ T) {n : ℕ} {hn : 0 < n} {g : Fin n → S} :
    IsAlgZeroSumFree R hPT hn (e ∘ g) ↔ IsAlgZeroSumFree R hPS hn g :=
  ⟨fun h ↦ h.of_map e.toAddHom, fun h ↦ h.map_of_injective e.toAddHom e.injective⟩
/-- Agreement of `IsAlgZeroSumFree` with `AddCommMonoid.IsAlgZeroSumFree` on periodic additive
abelian groups. -/
theorem isAlgZeroSumFree_addCommGroup_iff {R G : Type*} [CommRing R] [AddCommGroup G]
    (hP : Semigroup.IsPeriodic (Multiplicative G)) {n : ℕ} (hn : 0 < n) (g : Fin n → G) :
    IsAlgZeroSumFree R hP hn g ↔ AddCommMonoid.IsAlgZeroSumFree R g := by
  simp only [isAlgZeroSumFree_iff, AddCommMonoid.isAlgZeroSumFree_iff, finsetProd_eq_prod,
    AddSemigroup.idemp_eq_zero]
end AlgZeroSumFree

section AlgZeroSumConst
variable (S R : Type*) [AddCommSemigroup S] (hP : Semigroup.IsPeriodic (Multiplicative S))
  [CommRing R]
/-- The *extended algebraic zero-sum constant* $d(S, R) \in \mathbb{N} \cup \{\infty\}$ of a
periodic commutative additive semigroup $S$ over $R$. -/
noncomputable def enatAlgZeroSumConst : ℕ∞ :=
  ⨆ (n : ℕ) (_ : n = 0 ∨ ∃ (hn : 0 < n) (T : Fin n → S), IsAlgZeroSumFree R hP hn T), (n : ℕ∞)
lemma enatAlgZeroSumConst_def :
    enatAlgZeroSumConst S R hP =
      ⨆ (n : ℕ) (_ : n = 0 ∨ ∃ (hn : 0 < n) (T : Fin n → S), IsAlgZeroSumFree R hP hn T),
        (n : ℕ∞) := rfl
/-- The *algebraic zero-sum constant* in `ℕ`, defined as `(enatAlgZeroSumConst S R hP).toNat`. -/
noncomputable def algZeroSumConst : ℕ := (enatAlgZeroSumConst S R hP).toNat
lemma algZeroSumConst_def : algZeroSumConst S R hP = (enatAlgZeroSumConst S R hP).toNat := rfl
end AlgZeroSumConst

section AlgZeroSumConstAPI
variable {S T R : Type*} [AddCommSemigroup S] [AddCommSemigroup T] [CommRing R]

@[simp] theorem enatAlgZeroSumConst_eq_zero_of_isEmpty [IsEmpty S]
    (hP : Semigroup.IsPeriodic (Multiplicative S)) : enatAlgZeroSumConst S R hP = 0 := by
  rw [enatAlgZeroSumConst_def]; refine le_antisymm (iSup₂_le fun n hn ↦ ?_) zero_le
  rcases hn with rfl | ⟨hn, g, _⟩
  · exact le_rfl
  · exact False.elim (IsEmpty.false (g ⟨0, hn⟩))
@[simp] theorem algZeroSumConst_eq_zero_of_isEmpty [IsEmpty S]
    (hP : Semigroup.IsPeriodic (Multiplicative S)) : algZeroSumConst S R hP = 0 := by
  rw [algZeroSumConst_def, enatAlgZeroSumConst_eq_zero_of_isEmpty]; rfl
/-- Any algebraically zero-sum-free sequence of length `n` bounds `enatAlgZeroSumConst` below. -/
theorem le_enatAlgZeroSumConst_of_isAlgZeroSumFree
    {hP : Semigroup.IsPeriodic (Multiplicative S)} {n : ℕ} {hn : 0 < n} {g : Fin n → S}
    (hg : IsAlgZeroSumFree R hP hn g) : (n : ℕ∞) ≤ enatAlgZeroSumConst S R hP := by
  rw [enatAlgZeroSumConst_def]; exact le_iSup_of_le n (le_iSup_of_le (Or.inr ⟨hn, g, hg⟩) le_rfl)
/-- Upper-bound characterization of `enatAlgZeroSumConst S R hP ≤ d`. -/
theorem enatAlgZeroSumConst_le_iff {hP : Semigroup.IsPeriodic (Multiplicative S)} {d : ℕ} :
    enatAlgZeroSumConst S R hP ≤ (d : ℕ∞) ↔
      ∀ g : Fin (d + 1) → S, ¬ IsAlgZeroSumFree R hP (Nat.succ_pos d) g := by
  refine ⟨fun hle g hg ↦ ?_, fun hnone ↦ ?_⟩
  · have h1 := (le_enatAlgZeroSumConst_of_isAlgZeroSumFree hg).trans hle
    rw [ENat.natCast_le_natCast] at h1; omega
  · rw [enatAlgZeroSumConst_def]; refine iSup₂_le fun n hn ↦ ?_; rw [ENat.natCast_le_natCast]
    rcases hn with rfl | ⟨_, g, hg⟩
    · exact Nat.zero_le d
    · by_contra hgt; have hle : d + 1 ≤ n := by omega
      exact hnone (g ∘ Fin.castLE hle)
        (hg.comp_injective (Nat.succ_pos d) (Fin.castLE_injective hle))
/-- Strict lower-bound characterization of `n < enatAlgZeroSumConst S R hP`. -/
theorem lt_enatAlgZeroSumConst_iff {hP : Semigroup.IsPeriodic (Multiplicative S)} {n : ℕ} :
    (n : ℕ∞) < enatAlgZeroSumConst S R hP ↔
      ∃ g : Fin (n + 1) → S, IsAlgZeroSumFree R hP (Nat.succ_pos n) g := by
  rw [← not_le, enatAlgZeroSumConst_le_iff]; push Not; rfl
/-- Finite lower bound on `algZeroSumConst` when `enatAlgZeroSumConst S R hP ≠ ⊤`. -/
theorem le_algZeroSumConst_of_isAlgZeroSumFree
    {hP : Semigroup.IsPeriodic (Multiplicative S)} (hfin : enatAlgZeroSumConst S R hP ≠ ⊤)
    {n : ℕ} {hn : 0 < n} {g : Fin n → S} (hg : IsAlgZeroSumFree R hP hn g) :
    n ≤ algZeroSumConst S R hP := by
  have h1 := le_enatAlgZeroSumConst_of_isAlgZeroSumFree hg
  rwa [algZeroSumConst_def, ← ENat.natCast_le_natCast (n := n), ENat.natCast_toNat hfin]
variable (R)
/-- Monotonicity of `enatAlgZeroSumConst` along injective additive semigroup homomorphisms. -/
theorem enatAlgZeroSumConst_le_of_injective
    {hPS : Semigroup.IsPeriodic (Multiplicative S)}
    {hPT : Semigroup.IsPeriodic (Multiplicative T)} (f : S →ₙ+ T) (hf : Function.Injective f) :
    enatAlgZeroSumConst S R hPS ≤ enatAlgZeroSumConst T R hPT := by
  rw [enatAlgZeroSumConst_def]; refine iSup₂_le fun n hn ↦ ?_
  rcases hn with rfl | ⟨_, g, hg⟩
  · exact zero_le
  · exact le_enatAlgZeroSumConst_of_isAlgZeroSumFree (hg.map_of_injective f hf)
/-- Isomorphism invariance of `enatAlgZeroSumConst`. -/
theorem enatAlgZeroSumConst_congr
    {hPS : Semigroup.IsPeriodic (Multiplicative S)}
    {hPT : Semigroup.IsPeriodic (Multiplicative T)} (e : S ≃+ T) :
    enatAlgZeroSumConst S R hPS = enatAlgZeroSumConst T R hPT :=
  le_antisymm (enatAlgZeroSumConst_le_of_injective R e.toAddHom e.injective)
    (enatAlgZeroSumConst_le_of_injective R e.symm.toAddHom e.symm.injective)
/-- Isomorphism invariance of `algZeroSumConst`. -/
theorem algZeroSumConst_congr
    {hPS : Semigroup.IsPeriodic (Multiplicative S)}
    {hPT : Semigroup.IsPeriodic (Multiplicative T)} (e : S ≃+ T) :
    algZeroSumConst S R hPS = algZeroSumConst T R hPT := by
  rw [algZeroSumConst_def, algZeroSumConst_def, enatAlgZeroSumConst_congr R e]
/-- Group agreement: on any periodic additive abelian group `G`, `enatAlgZeroSumConst` coincides
with `AddCommGroup.enatAlgZeroSumConst`. -/
theorem enatAlgZeroSumConst_eq_addCommGroup (G : Type*) [AddCommGroup G]
    (hP : Semigroup.IsPeriodic (Multiplicative G)) :
    enatAlgZeroSumConst G R hP = AddCommGroup.enatAlgZeroSumConst G R := by
  refine le_antisymm ?_ ?_
  · rw [enatAlgZeroSumConst_def]; refine iSup₂_le fun n hn ↦ ?_
    rcases hn with rfl | ⟨hn_pos, g, hg⟩
    · exact zero_le
    · exact AddCommGroup.le_enatAlgZeroSumConst_of_isAlgZeroSumFree
        ((isAlgZeroSumFree_addCommGroup_iff hP hn_pos g).mp hg)
  · rw [AddCommGroup.enatAlgZeroSumConst_def]; refine iSup₂_le fun n hn ↦ ?_
    rcases hn with rfl | ⟨g, hg⟩
    · exact zero_le
    · rcases Nat.eq_zero_or_pos n with rfl | hn_pos
      · exact zero_le
      · exact le_enatAlgZeroSumConst_of_isAlgZeroSumFree
          ((isAlgZeroSumFree_addCommGroup_iff hP hn_pos g).mpr hg)
/-- Group agreement in `ℕ`: `algZeroSumConst` coincides with `AddCommGroup.algZeroSumConst`. -/
theorem algZeroSumConst_eq_addCommGroup (G : Type*) [AddCommGroup G]
    (hP : Semigroup.IsPeriodic (Multiplicative G)) :
    algZeroSumConst G R hP = AddCommGroup.algZeroSumConst G R := by
  rw [algZeroSumConst_def, AddCommGroup.algZeroSumConst_def, enatAlgZeroSumConst_eq_addCommGroup]
/-- In a band (semigroup of idempotents), `d(S, R) = 0` over any nontrivial commutative ring `R`. -/
theorem enatAlgZeroSumConst_eq_zero_of_forall_isIdempotentElem [Nontrivial R]
    (hP : Semigroup.IsPeriodic (Multiplicative S))
    (hid : ∀ x : S, IsIdempotentElem (Multiplicative.ofAdd x)) :
    enatAlgZeroSumConst S R hP = 0 := by
  refine le_antisymm ?_ zero_le; rw [← Nat.cast_zero, enatAlgZeroSumConst_le_iff]
  exact fun g hg ↦ hg.not_isIdempotentElem 0 (hid (g 0))
/-- Finite band vanishing: `algZeroSumConst S R hP = 0` when every element of `S` is idempotent. -/
theorem algZeroSumConst_eq_zero_of_forall_isIdempotentElem [Nontrivial R]
    (hP : Semigroup.IsPeriodic (Multiplicative S))
    (hid : ∀ x : S, IsIdempotentElem (Multiplicative.ofAdd x)) :
    algZeroSumConst S R hP = 0 := by
  rw [algZeroSumConst_def, enatAlgZeroSumConst_eq_zero_of_forall_isIdempotentElem R hP hid]; rfl
end AlgZeroSumConstAPI

section Epsilon
variable {S : Type*} [AddCommSemigroup S] (hP : Semigroup.IsPeriodic (Multiplicative S))
/-- Indicator `ε_a`: `0` if `⟨a⟩` is a group (`monogenicIndex hP a = 1`), `1` otherwise. -/
noncomputable def epsilon (a : S) : ℕ :=
  let _ := Classical.propDecidable; if AddSemigroup.monogenicIndex hP a = 1 then 0 else 1
lemma epsilon_def (a : S) :
    epsilon hP a =
      let _ := Classical.propDecidable; if AddSemigroup.monogenicIndex hP a = 1 then 0 else 1 := rfl
/-- `epsilon hP a = 0` iff `monogenicIndex hP a = 1`. -/
theorem epsilon_eq_zero_iff_monogenicIndex {a : S} :
    epsilon hP a = 0 ↔ AddSemigroup.monogenicIndex hP a = 1 := by
  classical rw [epsilon_def]; dsimp only; split_ifs with h <;> simp [h]
/-- `epsilon hP a = 0` iff the Green $\mathcal{H}$-class of `a` is a subgroup set. -/
theorem epsilon_eq_zero_iff_isSubgroupSet_greenHClass {a : S} :
    epsilon hP a = 0 ↔ Semigroup.IsSubgroupSet (Semigroup.greenHClass (Multiplicative.ofAdd a)) :=
  (epsilon_eq_zero_iff_monogenicIndex hP).trans
    ((isSubgroupSet_greenHClass_tfae_of_isPeriodic hP a).out 4 1)
/-- Conditional formula for `epsilon hP a` in terms of `IsSubgroupSet (greenHClass a)`. -/
theorem epsilon_eq_ite_isSubgroupSet_greenHClass (a : S) :
    let _ := Classical.propDecidable
    epsilon hP a = if Semigroup.IsSubgroupSet
      (Semigroup.greenHClass (Multiplicative.ofAdd a)) then 0 else 1 := by
  classical simp only [epsilon_def, (isSubgroupSet_greenHClass_tfae_of_isPeriodic hP a).out 4 1]
/-- `epsilon hP a = 0` iff the monogenic subsemigroup `⟨a⟩` is a group. -/
theorem epsilon_eq_zero_iff {a : S} :
    epsilon hP a = 0 ↔
      Semigroup.IsSubgroupSet
        (Subsemigroup.closure ({Multiplicative.ofAdd a} : Set (Multiplicative S)) :
          Set (Multiplicative S)) := by
  rw [epsilon_eq_zero_iff_monogenicIndex]
  have hhip := AddSemigroup.hasIndexPeriod_monogenicIndex_period hP a
  refine ⟨fun hm ↦ ?_, fun hsub ↦
    hhip.memSubgroup_iff_index_eq_one.mp ⟨_, hsub, Subsemigroup.subset_closure rfl⟩⟩
  have hge := hhip.isSubgroupSet_ge
  have hset : {y : Multiplicative S | ∃ k : ℕ+, AddSemigroup.monogenicIndex hP a ≤ k ∧
        y = Semigroup.ppow (Multiplicative.ofAdd a) k} =
      (Subsemigroup.closure ({Multiplicative.ofAdd a} : Set (Multiplicative S)) :
        Set (Multiplicative S)) := by
    ext y; simp only [Set.mem_ofPred_eq, SetLike.mem_coe,
      Semigroup.mem_closure_singleton_iff_exists_ppow, hm]
    exact ⟨fun ⟨k, _, hy⟩ ↦ ⟨k, hy.symm⟩,
      fun ⟨k, hy⟩ ↦ ⟨k, (PNat.coe_le_coe 1 k).mp k.pos, hy.symm⟩⟩
  rwa [← hset]
/-- `epsilon hP a = 1` iff the monogenic subsemigroup `⟨a⟩` is not a group. -/
theorem epsilon_eq_one_iff {a : S} :
    epsilon hP a = 1 ↔
      ¬ Semigroup.IsSubgroupSet
        (Subsemigroup.closure ({Multiplicative.ofAdd a} : Set (Multiplicative S)) :
          Set (Multiplicative S)) := by
  classical rw [← epsilon_eq_zero_iff hP, epsilon_def]; dsimp only; split_ifs <;> simp [*]
/-- `epsilon hP a = 1` iff `monogenicIndex hP a ≠ 1`. -/
theorem epsilon_eq_one_iff_monogenicIndex {a : S} :
    epsilon hP a = 1 ↔ AddSemigroup.monogenicIndex hP a ≠ 1 := by
  rw [epsilon_eq_one_iff hP, ← epsilon_eq_zero_iff hP, epsilon_eq_zero_iff_monogenicIndex]
/-- Every element satisfies `epsilon hP a ≤ 1`. -/
theorem epsilon_le_one (a : S) : epsilon hP a ≤ 1 := by
  classical rw [epsilon_def]; dsimp only; split_ifs <;> omega
/-- Every idempotent element satisfies `epsilon hP e = 0`. -/
theorem epsilon_eq_zero_of_isIdempotentElem {e : S}
    (he : IsIdempotentElem (Multiplicative.ofAdd e)) : epsilon hP e = 0 :=
  (epsilon_eq_zero_iff_isSubgroupSet_greenHClass hP).mpr
    (Semigroup.isSubgroupSet_greenHClass_of_isIdempotentElem he)
end Epsilon

section IdealChainDepth
variable (S : Type*) [AddCommSemigroup S]
/-- Strictly ascending principal-ideal chain depth $\psi(a) \in \mathbb{N} \cup \{\infty\}$
starting from $a \in S$. -/
noncomputable def idealChainDepth (a : S) : ℕ∞ :=
  ⨆ (ℓ : ℕ) (_ : ∃ f : Fin (ℓ + 1) → S, f 0 = a ∧ ∀ i : Fin ℓ,
    Semigroup.GreenJLE (Multiplicative.ofAdd (f i.castSucc)) (Multiplicative.ofAdd (f i.succ)) ∧
      ¬ Semigroup.GreenH (Multiplicative.ofAdd (f i.castSucc)) (Multiplicative.ofAdd (f i.succ))),
    (ℓ : ℕ∞)
lemma idealChainDepth_def (a : S) :
    idealChainDepth S a =
      ⨆ (ℓ : ℕ) (_ : ∃ f : Fin (ℓ + 1) → S, f 0 = a ∧ ∀ i : Fin ℓ,
        Semigroup.GreenJLE (Multiplicative.ofAdd (f i.castSucc))
          (Multiplicative.ofAdd (f i.succ)) ∧
        ¬ Semigroup.GreenH (Multiplicative.ofAdd (f i.castSucc))
          (Multiplicative.ofAdd (f i.succ))), (ℓ : ℕ∞) := rfl
/-- Finite principal-ideal chain depth $\psi(a) \in \mathbb{N}$ via `ENat.toNat`. -/
noncomputable def finIdealChainDepth (a : S) : ℕ := (idealChainDepth S a).toNat
lemma finIdealChainDepth_def (a : S) : finIdealChainDepth S a = (idealChainDepth S a).toNat := rfl
/-- Maximum principal-ideal chain length $\Psi(S) = \sup_{a \in S} \psi(a) \in \mathbb{N} \cup
\{\infty\}$. -/
noncomputable def maxIdealChainDepth : ℕ∞ := ⨆ a : S, idealChainDepth S a
lemma maxIdealChainDepth_def : maxIdealChainDepth S = ⨆ a : S, idealChainDepth S a := rfl
/-- Finite maximum principal-ideal chain length $\Psi(S) \in \mathbb{N}$ via `ENat.toNat`. -/
noncomputable def finMaxIdealChainDepth : ℕ := (maxIdealChainDepth S).toNat
lemma finMaxIdealChainDepth_def : finMaxIdealChainDepth S = (maxIdealChainDepth S).toNat := rfl
variable {S}
/-- A strictly ascending principal-ideal chain of length `ℓ` bounds `idealChainDepth S a` below. -/
theorem le_idealChainDepth_of_chain {a : S} {ℓ : ℕ} (f : Fin (ℓ + 1) → S) (hf0 : f 0 = a)
    (hf : ∀ i : Fin ℓ,
      Semigroup.GreenJLE (Multiplicative.ofAdd (f i.castSucc))
          (Multiplicative.ofAdd (f i.succ)) ∧
        ¬ Semigroup.GreenH (Multiplicative.ofAdd (f i.castSucc))
          (Multiplicative.ofAdd (f i.succ))) :
    (ℓ : ℕ∞) ≤ idealChainDepth S a := by
  rw [idealChainDepth_def]; exact le_iSup_of_le ℓ (le_iSup_of_le ⟨f, hf0, hf⟩ le_rfl)
/-- Each local chain depth is bounded above by `maxIdealChainDepth S`. -/
theorem idealChainDepth_le_maxIdealChainDepth (a : S) :
    idealChainDepth S a ≤ maxIdealChainDepth S := le_iSup (idealChainDepth S) a
private lemma greenJ_ofAdd_iff_greenH_aux {x y : S} :
    Semigroup.GreenJ (Multiplicative.ofAdd x) (Multiplicative.ofAdd y) ↔
      Semigroup.GreenH (Multiplicative.ofAdd x) (Multiplicative.ofAdd y) := by
  have hJL : ∀ u v : S, Semigroup.GreenJLE (Multiplicative.ofAdd u) (Multiplicative.ofAdd v) ↔
      Semigroup.GreenLLE (Multiplicative.ofAdd u) (Multiplicative.ofAdd v) := fun u v ↦ by
    simp only [Semigroup.greenJLE_iff, Semigroup.greenLLE_iff]
    exact ⟨fun ⟨p, q, hpq⟩ ↦ ⟨p * q, by
        rw [mul_assoc, mul_comm q ↑(Multiplicative.ofAdd v), ← mul_assoc, hpq]⟩,
      fun ⟨p, hp⟩ ↦ ⟨p, 1, by rw [mul_one, hp]⟩⟩
  have hLR : ∀ u v : S, Semigroup.GreenLLE (Multiplicative.ofAdd u) (Multiplicative.ofAdd v) ↔
      Semigroup.GreenRLE (Multiplicative.ofAdd u) (Multiplicative.ofAdd v) := fun u v ↦ by
    simp only [Semigroup.greenLLE_iff, Semigroup.greenRLE_iff]
    exact ⟨fun ⟨p, hp⟩ ↦ ⟨p, by rw [mul_comm, hp]⟩, fun ⟨p, hp⟩ ↦ ⟨p, by rw [mul_comm, hp]⟩⟩
  rw [Semigroup.greenJ_iff, Semigroup.greenH_iff, Semigroup.greenL_iff, Semigroup.greenR_iff,
    hJL x y, hJL y x]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2⟩, ⟨(hLR x y).mp h1, (hLR y x).mp h2⟩⟩, fun ⟨hL, _⟩ ↦ hL⟩
private lemma chain_greenJLE_and_not_greenH {ℓ : ℕ} {f : Fin (ℓ + 1) → S}
    (hf : ∀ i : Fin ℓ,
      Semigroup.GreenJLE (Multiplicative.ofAdd (f i.castSucc))
          (Multiplicative.ofAdd (f i.succ)) ∧
        ¬ Semigroup.GreenH (Multiplicative.ofAdd (f i.castSucc))
          (Multiplicative.ofAdd (f i.succ)))
    {q : ℕ} (hq : q < ℓ + 1) : ∀ p : ℕ, (hp : p < ℓ + 1) → p < q →
      Semigroup.GreenJLE (Multiplicative.ofAdd (f ⟨p, hp⟩)) (Multiplicative.ofAdd (f ⟨q, hq⟩)) ∧
        ¬ Semigroup.GreenH (Multiplicative.ofAdd (f ⟨p, hp⟩))
          (Multiplicative.ofAdd (f ⟨q, hq⟩)) := by
  induction q with
  | zero => intro _ _ hpq; omega
  | succ q ih =>
    intro p hp hpq; rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hpq) with hpq' | rfl
    · obtain ⟨h1, h2⟩ := ih (by omega) p hp hpq'; obtain ⟨h3, _⟩ := hf ⟨q, by omega⟩
      exact ⟨h1.trans h3, fun hH ↦ h2 <| greenJ_ofAdd_iff_greenH_aux.mp
        ⟨h1, h3.trans (greenJ_ofAdd_iff_greenH_aux.mpr hH).2⟩⟩
    · exact hf ⟨p, by omega⟩
private lemma chain_injective {ℓ : ℕ} {f : Fin (ℓ + 1) → S}
    (hf : ∀ i : Fin ℓ,
      Semigroup.GreenJLE (Multiplicative.ofAdd (f i.castSucc))
          (Multiplicative.ofAdd (f i.succ)) ∧
        ¬ Semigroup.GreenH (Multiplicative.ofAdd (f i.castSucc))
          (Multiplicative.ofAdd (f i.succ))) :
    Function.Injective f := fun i j heq ↦ by
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact False.elim ((chain_greenJLE_and_not_greenH hf j.isLt i.1 i.isLt hij).2
      (heq ▸ Semigroup.GreenH.refl _))
  · rfl
  · exact False.elim ((chain_greenJLE_and_not_greenH hf i.isLt j.1 j.isLt hji).2
      (heq ▸ Semigroup.GreenH.refl _))
/-- Cardinality bound `idealChainDepth S a + 1 ≤ Nat.card S` on finite commutative semigroups. -/
theorem idealChainDepth_add_one_le_card_of_finite [Finite S] (a : S) :
    idealChainDepth S a + 1 ≤ Nat.card S := by
  let _ : Fintype S := Fintype.ofFinite S; rw [idealChainDepth_def]
  have hle : (⨆ (ℓ : ℕ) (_ : ∃ f : Fin (ℓ + 1) → S, f 0 = a ∧ ∀ i : Fin ℓ,
      Semigroup.GreenJLE (Multiplicative.ofAdd (f i.castSucc)) (Multiplicative.ofAdd (f i.succ)) ∧
        ¬ Semigroup.GreenH (Multiplicative.ofAdd (f i.castSucc)) (Multiplicative.ofAdd (f i.succ))),
      (ℓ : ℕ∞)) ≤ ((Nat.card S - 1 : ℕ) : ℕ∞) := by
    refine iSup₂_le fun ℓ ⟨f, _, hf⟩ ↦ ?_; rw [ENat.natCast_le_natCast]
    have hcard : ℓ + 1 ≤ Nat.card S := by
      simpa using Fintype.card_le_of_injective f (chain_injective hf)
    omega
  have ha : 1 ≤ Nat.card S := Nat.card_pos_iff.mpr ⟨⟨a⟩, inferInstance⟩
  calc _ ≤ ((Nat.card S - 1 : ℕ) : ℕ∞) + 1 := add_le_add hle le_rfl
    _ = ((Nat.card S : ℕ) : ℕ∞) := by exact_mod_cast Nat.sub_add_cancel ha
/-- Every element in a finite commutative semigroup has finite `idealChainDepth`. -/
theorem idealChainDepth_lt_top_of_finite [Finite S] (a : S) : idealChainDepth S a < ⊤ :=
  lt_of_le_of_lt (le_self_add.trans (idealChainDepth_add_one_le_card_of_finite a))
    (ENat.natCast_lt_top _)
/-- Every finite commutative semigroup has finite `maxIdealChainDepth`. -/
theorem maxIdealChainDepth_lt_top_of_finite [Finite S] : maxIdealChainDepth S < ⊤ :=
  lt_of_le_of_lt (iSup_le fun a ↦ le_self_add.trans (idealChainDepth_add_one_le_card_of_finite a))
    (ENat.natCast_lt_top _)
/-- Finite inequality `finIdealChainDepth S a ≤ finMaxIdealChainDepth S` on finite `S`. -/
theorem finIdealChainDepth_le_finMaxIdealChainDepth [Finite S] (a : S) :
    finIdealChainDepth S a ≤ finMaxIdealChainDepth S := by
  rw [finIdealChainDepth_def, finMaxIdealChainDepth_def]
  exact ENat.toNat_le_of_le_natCast ((idealChainDepth_le_maxIdealChainDepth a).trans_eq
    (ENat.natCast_toNat maxIdealChainDepth_lt_top_of_finite.ne).symm)
@[simp] theorem maxIdealChainDepth_eq_zero_of_isEmpty [IsEmpty S] :
    maxIdealChainDepth S = 0 := by rw [maxIdealChainDepth_def]; exact iSup_of_empty _
@[simp] theorem finMaxIdealChainDepth_eq_zero_of_isEmpty [IsEmpty S] :
    finMaxIdealChainDepth S = 0 := by
  rw [finMaxIdealChainDepth_def, maxIdealChainDepth_eq_zero_of_isEmpty]; rfl
/-- Strict principal-ideal step inequality `idealChainDepth S b + 1 ≤ idealChainDepth S a`. -/
theorem idealChainDepth_add_one_le_of_greenJLE_not_greenH {a b : S}
    (hle : Semigroup.GreenJLE (Multiplicative.ofAdd a) (Multiplicative.ofAdd b))
    (hnH : ¬ Semigroup.GreenH (Multiplicative.ofAdd a) (Multiplicative.ofAdd b)) :
    idealChainDepth S b + 1 ≤ idealChainDepth S a := by
  have hex : ∀ ℓ : ℕ, (∃ g : Fin (ℓ + 1) → S, g 0 = b ∧ ∀ i : Fin ℓ,
      Semigroup.GreenJLE (Multiplicative.ofAdd (g i.castSucc)) (Multiplicative.ofAdd (g i.succ)) ∧
        ¬ Semigroup.GreenH (Multiplicative.ofAdd (g i.castSucc))
          (Multiplicative.ofAdd (g i.succ))) → ((ℓ + 1 : ℕ) : ℕ∞) ≤ idealChainDepth S a := by
    rintro ℓ ⟨g, hg0, hg⟩
    refine le_idealChainDepth_of_chain (Fin.cons a g) rfl (Fin.cases ?_ fun j ↦ hg j)
    refine ⟨?_, ?_⟩ <;> simpa only [Fin.castSucc_zero, Fin.succ_zero_eq_one,
      Fin.cons_zero, Fin.cons_one, hg0]
  by_cases htop : idealChainDepth S a = ⊤
  · rw [htop]; exact le_top
  · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp htop
    have hk_ge : ∀ ℓ : ℕ, (∃ g : Fin (ℓ + 1) → S, g 0 = b ∧ ∀ i : Fin ℓ,
        Semigroup.GreenJLE (Multiplicative.ofAdd (g i.castSucc))
            (Multiplicative.ofAdd (g i.succ)) ∧
          ¬ Semigroup.GreenH (Multiplicative.ofAdd (g i.castSucc))
            (Multiplicative.ofAdd (g i.succ))) → ℓ + 1 ≤ k := fun ℓ hℓ ↦ by
      have h1 := hex ℓ hℓ; rwa [← hk, Nat.cast_le] at h1
    have hble : idealChainDepth S b ≤ ((k - 1 : ℕ) : ℕ∞) := by
      rw [idealChainDepth_def]; refine iSup₂_le fun ℓ hℓ ↦ ?_
      rw [ENat.natCast_le_natCast]; have := hk_ge ℓ hℓ; omega
    have hk_pos : 1 ≤ k := by
      have h1 := hex 0 ⟨fun _ ↦ b, rfl, fun i ↦ i.elim0⟩; rwa [← hk, Nat.cast_le] at h1
    calc idealChainDepth S b + 1 ≤ ((k - 1 : ℕ) : ℕ∞) + 1 := add_le_add hble le_rfl
      _ = (k : ℕ∞) := by exact_mod_cast Nat.sub_add_cancel hk_pos
      _ = idealChainDepth S a := hk
end IdealChainDepth

section SchutzenbergerHomAndInvariant
attribute [local instance] schutzenbergerGroupCommGroup
/-- Canonical additive semigroup homomorphism `π_a : St(H_a) →ₙ+ Additive (Γ(H_a))`. -/
noncomputable def stabInSchutzenbergerAddHom (S : Type*) [AddCommSemigroup S] (a : S) :
    ↥(stabInAddSubsemigroup S
        (Multiplicative.toAdd '' Semigroup.greenHClass (Multiplicative.ofAdd a))) →ₙ+
      Additive (Semigroup.SchutzenbergerGroup (Multiplicative.ofAdd a)) where
  toFun c := Additive.ofMul (Semigroup.schutzenbergerPermOpHom (Multiplicative.ofAdd a)
    ⟨WithOne.coe (Multiplicative.ofAdd c.1), coe_ofAdd_mem_schutzenbergerStab_iff.mpr c.2⟩)
  map_add' x y := by
    have hmul : (⟨WithOne.coe (Multiplicative.ofAdd (x + y).1),
        coe_ofAdd_mem_schutzenbergerStab_iff.mpr (x + y).2⟩ :
        Semigroup.schutzenbergerSubmonoid (Multiplicative.ofAdd a)) =
      ⟨WithOne.coe (Multiplicative.ofAdd x.1), coe_ofAdd_mem_schutzenbergerStab_iff.mpr x.2⟩ *
      ⟨WithOne.coe (Multiplicative.ofAdd y.1), coe_ofAdd_mem_schutzenbergerStab_iff.mpr y.2⟩ :=
      Subtype.ext (by simp [ofAdd_add, WithOne.coe_mul])
    rw [hmul, map_mul, ofMul_mul]

@[simp, grind =] theorem stabInSchutzenbergerAddHom_apply {S : Type*} [AddCommSemigroup S]
    (a : S) (c : ↥(stabInAddSubsemigroup S
      (Multiplicative.toAdd '' Semigroup.greenHClass (Multiplicative.ofAdd a)))) :
    stabInSchutzenbergerAddHom S a c = Additive.ofMul (Semigroup.schutzenbergerPermOpHom
      (Multiplicative.ofAdd a) ⟨WithOne.coe (Multiplicative.ofAdd c.1),
        coe_ofAdd_mem_schutzenbergerStab_iff.mpr c.2⟩) := rfl

/-- Surjectivity of `stabInSchutzenbergerAddHom` whenever `St(H_a)` is nonempty. -/
theorem stabInSchutzenbergerAddHom_surjective {S : Type*} [AddCommSemigroup S] {a : S}
    (hSt : (stabIn S (Multiplicative.toAdd ''
      Semigroup.greenHClass (Multiplicative.ofAdd a))).Nonempty) :
    Function.Surjective (stabInSchutzenbergerAddHom S a) := fun g ↦ by
  obtain ⟨t, ht, htg⟩ := schutzenbergerPermOpHom_surjective_of_stabIn_nonempty hSt g.toMul
  exact ⟨⟨t, ht⟩, Additive.toMul.injective htg⟩
/-- Every idempotent in `St(H_a)` maps to `0` under `stabInSchutzenbergerAddHom`. -/
theorem stabInSchutzenbergerAddHom_idemp {S : Type*} [AddCommSemigroup S]
    (hP : Semigroup.IsPeriodic (Multiplicative S)) {a : S}
    (g : ↥(stabInAddSubsemigroup S
      (Multiplicative.toAdd '' Semigroup.greenHClass (Multiplicative.ofAdd a)))) :
    stabInSchutzenbergerAddHom S a (AddSemigroup.idemp (isPeriodic_addSubsemigroup hP _) g) =
      0 := by
  let hPW := isPeriodic_addSubsemigroup hP (stabInAddSubsemigroup S
    (Multiplicative.toAdd '' Semigroup.greenHClass (Multiplicative.ofAdd a)))
  have hid : AddSemigroup.idemp hPW g + AddSemigroup.idemp hPW g = AddSemigroup.idemp hPW g :=
    AddSemigroup.idemp_add_self hPW g
  have hadd : stabInSchutzenbergerAddHom S a (AddSemigroup.idemp hPW g) +
      stabInSchutzenbergerAddHom S a (AddSemigroup.idemp hPW g) =
      stabInSchutzenbergerAddHom S a (AddSemigroup.idemp hPW g) := by
    rw [← map_add, hid]
  exact add_right_cancel (hadd.trans (zero_add _).symm)
/-- Non-branching additive subsemigroup of `Additive (Γ(H_a))` inhabited iff `St(H_a)` is
nonempty. -/
def schutzenbergerAddSubsemigroup (S : Type*) [AddCommSemigroup S] (a : S) :
    AddSubsemigroup (Additive (Semigroup.SchutzenbergerGroup (Multiplicative.ofAdd a))) where
  carrier := {_g | (stabIn S (Multiplicative.toAdd ''
    Semigroup.greenHClass (Multiplicative.ofAdd a))).Nonempty}
  add_mem' h _ := h
/-- Periodicity of `Additive (Γ(H_a))` when `S` is periodic and `St(H_a)` is nonempty. -/
theorem isPeriodic_additive_schutzenbergerGroup {S : Type*} [AddCommSemigroup S]
    (hP : Semigroup.IsPeriodic (Multiplicative S)) {a : S}
    (hSt : (stabIn S (Multiplicative.toAdd ''
      Semigroup.greenHClass (Multiplicative.ofAdd a))).Nonempty) :
    Semigroup.IsPeriodic
      (Multiplicative (Additive (Semigroup.SchutzenbergerGroup (Multiplicative.ofAdd a)))) := by
  let W := stabInAddSubsemigroup S
    (Multiplicative.toAdd '' Semigroup.greenHClass (Multiplicative.ofAdd a))
  let φ : Multiplicative ↥W →ₙ*
      Multiplicative (Additive (Semigroup.SchutzenbergerGroup (Multiplicative.ofAdd a))) :=
    { toFun := fun t ↦
        Multiplicative.ofAdd (stabInSchutzenbergerAddHom S a (Multiplicative.toAdd t))
      map_mul' := fun _ _ ↦ congrArg Multiplicative.ofAdd
        ((stabInSchutzenbergerAddHom S a).map_add _ _) }
  refine (isPeriodic_addSubsemigroup hP W).of_surjective φ fun g ↦ ?_
  obtain ⟨t, ht⟩ := stabInSchutzenbergerAddHom_surjective hSt (Multiplicative.toAdd g)
  exact ⟨Multiplicative.ofAdd t, congrArg Multiplicative.ofAdd ht⟩
/-- Periodicity of `schutzenbergerAddSubsemigroup S a` when `S` is periodic. -/
theorem isPeriodic_schutzenbergerAddSubsemigroup {S : Type*} [AddCommSemigroup S]
    (hP : Semigroup.IsPeriodic (Multiplicative S)) (a : S) :
    Semigroup.IsPeriodic (Multiplicative ↥(schutzenbergerAddSubsemigroup S a)) := by
  by_cases hSt : (stabIn S (Multiplicative.toAdd ''
      Semigroup.greenHClass (Multiplicative.ofAdd a))).Nonempty
  · exact isPeriodic_addSubsemigroup (isPeriodic_additive_schutzenbergerGroup hP hSt) _
  · exact fun x ↦ False.elim (hSt (Multiplicative.toAdd x).2)
/-- The extended Schützenberger algebraic zero-sum invariant $d(\Gamma(H_a), R) \in \mathbb{N} \cup
\{\infty\}$ (`0` when $\mathrm{St}(H_a) = \emptyset$). -/
noncomputable def schutzenbergerInv (S R : Type*) [AddCommSemigroup S]
    (hP : Semigroup.IsPeriodic (Multiplicative S)) [CommRing R] (a : S) : ℕ∞ :=
  enatAlgZeroSumConst (↥(schutzenbergerAddSubsemigroup S a)) R
    (isPeriodic_schutzenbergerAddSubsemigroup hP a)
lemma schutzenbergerInv_def (S R : Type*) [AddCommSemigroup S]
    (hP : Semigroup.IsPeriodic (Multiplicative S)) [CommRing R] (a : S) :
    schutzenbergerInv S R hP a = enatAlgZeroSumConst (↥(schutzenbergerAddSubsemigroup S a)) R
      (isPeriodic_schutzenbergerAddSubsemigroup hP a) := rfl
/-- The finite Schützenberger algebraic zero-sum invariant in `ℕ` via `ENat.toNat`. -/
noncomputable def finSchutzenbergerInv (S R : Type*) [AddCommSemigroup S]
    (hP : Semigroup.IsPeriodic (Multiplicative S)) [CommRing R] (a : S) : ℕ :=
  (schutzenbergerInv S R hP a).toNat
lemma finSchutzenbergerInv_def (S R : Type*) [AddCommSemigroup S]
    (hP : Semigroup.IsPeriodic (Multiplicative S)) [CommRing R] (a : S) :
    finSchutzenbergerInv S R hP a = (schutzenbergerInv S R hP a).toNat := rfl
/-- Evaluation of `schutzenbergerInv` as `AddCommGroup.enatAlgZeroSumConst` when `St(H_a)` is
nonempty. -/
theorem schutzenbergerInv_of_stabIn_nonempty (S R : Type*) [AddCommSemigroup S]
    (hP : Semigroup.IsPeriodic (Multiplicative S)) [CommRing R] {a : S}
    (hSt : (stabIn S (Multiplicative.toAdd ''
      Semigroup.greenHClass (Multiplicative.ofAdd a))).Nonempty) :
    schutzenbergerInv S R hP a =
      AddCommGroup.enatAlgZeroSumConst
        (Additive (Semigroup.SchutzenbergerGroup (Multiplicative.ofAdd a))) R := by
  let e : ↥(schutzenbergerAddSubsemigroup S a) ≃+
      Additive (Semigroup.SchutzenbergerGroup (Multiplicative.ofAdd a)) :=
    { toFun := fun x ↦ x.1, invFun := fun g ↦ ⟨g, hSt⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
  rw [schutzenbergerInv_def,
    enatAlgZeroSumConst_congr R (hPT := isPeriodic_additive_schutzenbergerGroup hP hSt) e,
    enatAlgZeroSumConst_eq_addCommGroup]
/-- Vanishing of `schutzenbergerInv` when `St(H_a)` is empty. -/
theorem schutzenbergerInv_of_not_stabIn_nonempty (S R : Type*) [AddCommSemigroup S]
    (hP : Semigroup.IsPeriodic (Multiplicative S)) [CommRing R] {a : S}
    (hSt : ¬ (stabIn S (Multiplicative.toAdd ''
      Semigroup.greenHClass (Multiplicative.ofAdd a))).Nonempty) :
    schutzenbergerInv S R hP a = 0 := by
  have : IsEmpty ↥(schutzenbergerAddSubsemigroup S a) := ⟨fun x ↦ hSt x.2⟩
  rw [schutzenbergerInv_def, enatAlgZeroSumConst_eq_zero_of_isEmpty]
/-- Piecewise formula for `schutzenbergerInv` according as `St(H_a)` is nonempty or empty. -/
theorem schutzenbergerInv_eq_ite (S R : Type*) [AddCommSemigroup S]
    (hP : Semigroup.IsPeriodic (Multiplicative S)) [CommRing R] (a : S) :
    let _ := Classical.propDecidable
    schutzenbergerInv S R hP a =
      if (stabIn S (Multiplicative.toAdd ''
        Semigroup.greenHClass (Multiplicative.ofAdd a))).Nonempty
      then AddCommGroup.enatAlgZeroSumConst
        (Additive (Semigroup.SchutzenbergerGroup (Multiplicative.ofAdd a))) R else 0 := by
  classical split_ifs with hSt
  · exact schutzenbergerInv_of_stabIn_nonempty S R hP hSt
  · exact schutzenbergerInv_of_not_stabIn_nonempty S R hP hSt
/-- Evaluation of `finSchutzenbergerInv` when `St(H_a)` is nonempty. -/
theorem finSchutzenbergerInv_of_stabIn_nonempty (S R : Type*) [AddCommSemigroup S]
    (hP : Semigroup.IsPeriodic (Multiplicative S)) [CommRing R] {a : S}
    (hSt : (stabIn S (Multiplicative.toAdd ''
      Semigroup.greenHClass (Multiplicative.ofAdd a))).Nonempty) :
    finSchutzenbergerInv S R hP a =
      AddCommGroup.algZeroSumConst
        (Additive (Semigroup.SchutzenbergerGroup (Multiplicative.ofAdd a))) R := by
  rw [finSchutzenbergerInv_def, schutzenbergerInv_of_stabIn_nonempty S R hP hSt,
    AddCommGroup.algZeroSumConst_def]
/-- Vanishing of `finSchutzenbergerInv` when `St(H_a)` is empty. -/
theorem finSchutzenbergerInv_of_not_stabIn_nonempty (S R : Type*) [AddCommSemigroup S]
    (hP : Semigroup.IsPeriodic (Multiplicative S)) [CommRing R] {a : S}
    (hSt : ¬ (stabIn S (Multiplicative.toAdd ''
      Semigroup.greenHClass (Multiplicative.ofAdd a))).Nonempty) :
    finSchutzenbergerInv S R hP a = 0 := by
  rw [finSchutzenbergerInv_def, schutzenbergerInv_of_not_stabIn_nonempty S R hP hSt]; rfl
/-- Evaluation of `schutzenbergerInv` when `H_a` is a subgroup set. -/
theorem schutzenbergerInv_eq_of_isSubgroupSet_greenHClass (S R : Type*) [AddCommSemigroup S]
    (hP : Semigroup.IsPeriodic (Multiplicative S)) [CommRing R] {a : S}
    (hG : Semigroup.IsSubgroupSet (Semigroup.greenHClass (Multiplicative.ofAdd a))) :
    schutzenbergerInv S R hP a =
      AddCommGroup.enatAlgZeroSumConst
        (Additive (Semigroup.SchutzenbergerGroup (Multiplicative.ofAdd a))) R := by
  obtain ⟨e, _, _, hid, _, _⟩ := hG
  have he_stab : Multiplicative.toAdd e ∈ stabIn S (Multiplicative.toAdd ''
      Semigroup.greenHClass (Multiplicative.ofAdd a)) := by
    rw [mem_stabIn_iff]; rintro _ ⟨x, hx, rfl⟩; refine ⟨e * x, ?_, rfl⟩; rw [(hid x hx).1]; exact hx
  exact schutzenbergerInv_of_stabIn_nonempty S R hP ⟨Multiplicative.toAdd e, he_stab⟩
end SchutzenbergerHomAndInvariant

section SplittingFieldComplexityAndElementary
/-- A field `K` is a *splitting field* of a finite commutative periodic semigroup `S` if `K`
contains `exp(S)` distinct `exp(S)`-th roots of unity. -/
def IsSplittingField (S : Type*) [AddCommSemigroup S] [Fintype S]
    (hP : Semigroup.IsPeriodic (Multiplicative S)) (K : Type*) [Field K] : Prop :=
  Nat.card {ζ : K // ζ ^ (AddSemigroup.exponent S hP : ℕ) = 1} =
    (AddSemigroup.exponent S hP : ℕ)
lemma isSplittingField_def (S : Type*) [AddCommSemigroup S] [Fintype S]
    (hP : Semigroup.IsPeriodic (Multiplicative S)) (K : Type*) [Field K] :
    IsSplittingField S hP K =
      (Nat.card {ζ : K // ζ ^ (AddSemigroup.exponent S hP : ℕ) = 1} =
        (AddSemigroup.exponent S hP : ℕ)) := rfl
@[simp, grind =] theorem isSplittingField_iff (S : Type*) [AddCommSemigroup S] [Fintype S]
    (hP : Semigroup.IsPeriodic (Multiplicative S)) (K : Type*) [Field K] :
    IsSplittingField S hP K ↔
      Nat.card {ζ : K // ζ ^ (AddSemigroup.exponent S hP : ℕ) = 1} =
        (AddSemigroup.exponent S hP : ℕ) := Iff.rfl
/-- Equivalence between `IsSplittingField S hP K` and `HasEnoughRootsOfUnity K (exponent S hP)`. -/
theorem isSplittingField_iff_hasEnoughRootsOfUnity (S : Type*) [AddCommSemigroup S] [Fintype S]
    (hP : Semigroup.IsPeriodic (Multiplicative S)) (K : Type*) [Field K] :
    IsSplittingField S hP K ↔ HasEnoughRootsOfUnity K (AddSemigroup.exponent S hP : ℕ) :=
  HasEnoughRootsOfUnity.natCard_pow_eq_one_iff (AddSemigroup.exponent S hP).pos

/-- The generating idempotent complexity invariant
$\Lambda(S) = \min_{A} \bigl(1 + \sum_{a \in A} (\rho(a) - 1)\bigr)$ over generating finsets. -/
noncomputable def genIdempComplexity (S : Type*) [AddCommSemigroup S]
    (hP : Semigroup.IsPeriodic (Multiplicative S)) : ℕ :=
  sInf {n : ℕ | ∃ A : Finset S, AddSubsemigroup.closure (A : Set S) = ⊤ ∧
    n = 1 + ∑ a ∈ A, ((AddSemigroup.idempExp hP a : ℕ) - 1)}
lemma genIdempComplexity_def (S : Type*) [AddCommSemigroup S]
    (hP : Semigroup.IsPeriodic (Multiplicative S)) :
    genIdempComplexity S hP =
      sInf {n : ℕ | ∃ A : Finset S, AddSubsemigroup.closure (A : Set S) = ⊤ ∧
        n = 1 + ∑ a ∈ A, ((AddSemigroup.idempExp hP a : ℕ) - 1)} := rfl
private lemma genIdempComplexity_set_nonempty (S : Type*) [AddCommSemigroup S] [Finite S]
    (hP : Semigroup.IsPeriodic (Multiplicative S)) :
    {n : ℕ | ∃ A : Finset S, AddSubsemigroup.closure (A : Set S) = ⊤ ∧
      n = 1 + ∑ a ∈ A, ((AddSemigroup.idempExp hP a : ℕ) - 1)}.Nonempty := by
  let _ : Fintype S := Fintype.ofFinite S; exact ⟨_, Finset.univ, by ext x; simp, rfl⟩
/-- Positivity `1 ≤ genIdempComplexity S hP` on finite commutative semigroups. -/
theorem one_le_genIdempComplexity (S : Type*) [AddCommSemigroup S] [Finite S]
    (hP : Semigroup.IsPeriodic (Multiplicative S)) : 1 ≤ genIdempComplexity S hP := by
  obtain ⟨_, _, hA⟩ := Nat.sInf_mem (genIdempComplexity_set_nonempty S hP)
  rw [genIdempComplexity_def]; omega
/-- Attainment of `genIdempComplexity S hP` on a generating finset when `S` is finite. -/
theorem exists_finset_closure_eq_top_genIdempComplexity (S : Type*) [AddCommSemigroup S]
    [Finite S] (hP : Semigroup.IsPeriodic (Multiplicative S)) :
    ∃ A : Finset S, AddSubsemigroup.closure (A : Set S) = ⊤ ∧
      genIdempComplexity S hP = 1 + ∑ a ∈ A, ((AddSemigroup.idempExp hP a : ℕ) - 1) :=
  Nat.sInf_mem (genIdempComplexity_set_nonempty S hP)
/-- Any generating finset bounds `genIdempComplexity S hP` from above. -/
theorem genIdempComplexity_le_of_closure_eq_top {S : Type*} [AddCommSemigroup S]
    (hP : Semigroup.IsPeriodic (Multiplicative S)) {A : Finset S}
    (hA : AddSubsemigroup.closure (A : Set S) = ⊤) :
    genIdempComplexity S hP ≤ 1 + ∑ a ∈ A, ((AddSemigroup.idempExp hP a : ℕ) - 1) :=
  Nat.sInf_le ⟨A, hA, rfl⟩

/-- A commutative additive semigroup `S` is an *elementary semigroup* if it partitions into
`G ⊔ N` where `G` is a group subsemigroup whose identity `e_G` acts as identity on `S` and `N`
is a nilsemigroup ideal of `S`. -/
def IsElementarySemigroup (S : Type*) [AddCommSemigroup S] : Prop :=
  ∃ (G N : AddSubsemigroup S), Disjoint (G : Set S) (N : Set S) ∧ (∀ x : S, x ∈ G ∨ x ∈ N) ∧
    (∃ eG ∈ G, (∀ x : S, eG + x = x) ∧ ∀ g ∈ G, ∃ h ∈ G, g + h = eG) ∧
    (∀ s : S, ∀ x ∈ N, s + x ∈ N) ∧
    (∃ z ∈ N, (∀ s : S, s + z = z) ∧ ∀ x ∈ N, ∃ k : ℕ+, AddSemigroup.posNsmul k x = z)
lemma isElementarySemigroup_def (S : Type*) [AddCommSemigroup S] :
    IsElementarySemigroup S =
      (∃ (G N : AddSubsemigroup S), Disjoint (G : Set S) (N : Set S) ∧ (∀ x : S, x ∈ G ∨ x ∈ N) ∧
        (∃ eG ∈ G, (∀ x : S, eG + x = x) ∧ ∀ g ∈ G, ∃ h ∈ G, g + h = eG) ∧
        (∀ s : S, ∀ x ∈ N, s + x ∈ N) ∧
        (∃ z ∈ N, (∀ s : S, s + z = z) ∧ ∀ x ∈ N, ∃ k : ℕ+, AddSemigroup.posNsmul k x = z)) := rfl
@[simp, grind =] theorem isElementarySemigroup_iff (S : Type*) [AddCommSemigroup S] :
    IsElementarySemigroup S ↔
      ∃ (G N : AddSubsemigroup S), Disjoint (G : Set S) (N : Set S) ∧ (∀ x : S, x ∈ G ∨ x ∈ N) ∧
        (∃ eG ∈ G, (∀ x : S, eG + x = x) ∧ ∀ g ∈ G, ∃ h ∈ G, g + h = eG) ∧
        (∀ s : S, ∀ x ∈ N, s + x ∈ N) ∧
        (∃ z ∈ N, (∀ s : S, s + z = z) ∧ ∀ x ∈ N, ∃ k : ℕ+, AddSemigroup.posNsmul k x = z) :=
  Iff.rfl
private lemma isElementarySemigroup_map {U V : Type*} [AddCommSemigroup U] [AddCommSemigroup V]
    (φ : U ≃+ V) (hU : IsElementarySemigroup U) : IsElementarySemigroup V := by
  obtain ⟨G, N, hdisj, hpart, ⟨eG, heG, hid, hinv⟩, hideal, ⟨z, hzN, hz0, hnil⟩⟩ := hU
  refine ⟨G.map φ.toAddHom, N.map φ.toAddHom, ?_, fun y ↦ ?_,
    ⟨φ eG, ⟨eG, heG, rfl⟩, fun y ↦ ?_, ?_⟩, fun s y hy ↦ ?_,
    ⟨φ z, ⟨z, hzN, rfl⟩, fun s ↦ ?_, ?_⟩⟩
  · rw [Set.disjoint_left]; rintro _ ⟨x, hxG, rfl⟩ ⟨y, hyN, hyx⟩
    exact Set.disjoint_left.mp hdisj hxG (φ.injective hyx ▸ hyN)
  · rcases hpart (φ.symm y) with hG | hN
    · exact Or.inl ⟨φ.symm y, hG, φ.apply_symm_apply y⟩
    · exact Or.inr ⟨φ.symm y, hN, φ.apply_symm_apply y⟩
  · rw [← φ.apply_symm_apply y, ← map_add, hid]
  · rintro _ ⟨g, hgG, rfl⟩; obtain ⟨h, hhG, hgh⟩ := hinv g hgG
    refine ⟨φ h, ⟨h, hhG, rfl⟩, ?_⟩; change φ g + φ h = φ eG; rw [← map_add, hgh]
  · obtain ⟨x, hxN, rfl⟩ := hy; exact ⟨φ.symm s + x, hideal (φ.symm s) x hxN, by simp⟩
  · rw [← φ.apply_symm_apply s, ← map_add, hz0]
  · rintro _ ⟨x, hxN, rfl⟩; obtain ⟨k, hkx⟩ := hnil x hxN
    refine ⟨k, ?_⟩; change AddSemigroup.posNsmul k (φ x) = φ z
    rw [← AddSemigroup.map_posNsmul φ k x, hkx]
/-- Equivalence of `IsElementarySemigroup` under additive semigroup isomorphisms. -/
theorem isElementarySemigroup_congr {S T : Type*} [AddCommSemigroup S] [AddCommSemigroup T]
    (e : S ≃+ T) : IsElementarySemigroup S ↔ IsElementarySemigroup T :=
  ⟨isElementarySemigroup_map e, isElementarySemigroup_map e.symm⟩
end SplittingFieldComplexityAndElementary

end Papers.arxiv_2509_18724

end
