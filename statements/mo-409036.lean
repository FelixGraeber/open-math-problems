import Mathlib

/-!
# An explicit divisor sum for triples of subsets of a finite abelian group

Vlad Matei asks for a compact formula for ordered triples of equally large subsets
whose element sums add to zero. The operation is written multiplicatively below.
The three sizes may be chosen separately. For equal sizes k the three signed
binomial factors coincide, giving their cube. The number of terms is bounded by
the number of divisors of gcd(|G|,a,b,c).

Source: https://mathoverflow.net/questions/409036
Fedor Petrov suggested character projection in the source comments. The
single-subset character product is Lemma 2.5 of Michiel Kosters, "The subset
sum problem for finite abelian groups", https://arxiv.org/abs/1112.6294,
following Jiyou Li and Daqing Wan. Marcus Buffett's separate project statement
and proof (#135734 and #135745) express the equal-size count as a group-ring
coefficient and handle the infinite case. Here the finite answer is evaluated
in integers directly from the group order, element-order counts, and sizes.
-/
open Finset
namespace OMA.S_mo_409036
def weight (n d k : ℕ) : ℤ :=
  if d ∣ k then (-1)^(k+k/d) * (n/d).choose (k/d) else 0

noncomputable def triples (G : Type*) [CommGroup G] [Fintype G] (a b c : ℕ) : ℕ := by
  classical
  exact (((univ.powersetCard a) ×ˢ ((univ.powersetCard b) ×ˢ (univ.powersetCard c))).filter
    fun t : Finset G × Finset G × Finset G =>
      (∏ x ∈ t.1, x) * (∏ x ∈ t.2.1, x) * (∏ x ∈ t.2.2, x) = 1).card

noncomputable def orderCount (G : Type*) [CommGroup G] [Fintype G] (d : ℕ) : ℕ := by
  classical exact (univ.filter (fun g : G => orderOf g = d)).card

def common (n a b c : ℕ) := n.gcd (a.gcd (b.gcd c))
theorem main :
    ∀ (G : Type*) [CommGroup G] [Fintype G] (a b c : ℕ),
    (Fintype.card G : ℤ) * triples G a b c =
    ∑ d ∈ (common (Fintype.card G) a b c).divisors,
      (orderCount G d : ℤ) * (weight (Fintype.card G) d a *
        weight (Fintype.card G) d b * weight (Fintype.card G) d c) := by
  sorry

end OMA.S_mo_409036
