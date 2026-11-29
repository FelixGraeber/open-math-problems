import Mathlib.FieldTheory.PrimitiveElement

/-!
# Finding a primitive element from the intermediate fields

Source: https://math.stackexchange.com/questions/391917

The input gives all proper intermediate fields and an effective membership test for each.
For a large or infinite base field, successively combine a finite generating list, such as a
basis, testing at most two more distinct scalars than the number of proper intermediate
fields at each step. For a finite base, one may instead search a list of all elements of the
extension. Such a list can be obtained by enumerating coordinate tuples in a basis.
-/
namespace OMA.S_mse_391917
open IntermediateField
open scoped IntermediateField

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

structure FieldList (F E : Type*) [Field F] [Field E] [Algebra F E] where
  fields : List (IntermediateField F E)
  test : IntermediateField F E → E → Bool
  complete : ∀ K, K ∈ fields ↔ K ≠ ⊤
  correct : ∀ K ∈ fields, ∀ x, test K x = true ↔ x ∈ K

def acceptable (D : FieldList F E) (x y : E) (t : F) : Bool :=
  D.fields.all fun K => !(D.test K (x + t • y)) || (D.test K x && D.test K y)

def merge (D : FieldList F E) (pool : List F) (x y : E) : E :=
  x + ((pool.find? (acceptable D x y)).getD 0) • y

def combine (D : FieldList F E) (pool : List F) : List E → E
  | [] => 0
  | y :: ys => merge D pool (combine D pool ys) y

def exhaustive (D : FieldList F E) (entries : List E) : Option E :=
  entries.find? fun x => D.fields.all fun K => !(D.test K x)

def SearchCorrect (D : FieldList F E) : Prop :=
  (∀ (pool : List F), pool.Nodup → D.fields.length + 1 < pool.length →
    ∀ (gens : List E), adjoin F {x | x ∈ gens} = ⊤ → F⟮combine D pool gens⟯ = ⊤) ∧
  (∀ [Finite F] [FiniteDimensional F E] (entries : List E), (∀ x, x ∈ entries) →
    ∃ x, exhaustive D entries = some x ∧ F⟮x⟯ = ⊤)

theorem main : ∀ D : FieldList F E, SearchCorrect D := by
  sorry

end OMA.S_mse_391917
