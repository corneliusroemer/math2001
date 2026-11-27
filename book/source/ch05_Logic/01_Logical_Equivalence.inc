.. _logical_equivalence:

Logical equivalence
-------------------

Example
~~~~~~~

If you abstract away the numbers, definitions, equations and inequalities, you are left with pure
logic problems.  And the pure logic tactics like ``obtain``, ``apply``, ``constructor``, and so on
can still be used.

.. code-block:: lean

   example {P Q : Prop} (h1 : P ∨ Q) (h2 : ¬ Q) : P := by
     obtain hP | hQ := h1
     · apply hP
     · contradiction

It's hardly worth trying to write proofs like this in words.  The :math:`P` and :math:`Q` are
abstract propositions (``Prop``), and this is just a game of manipulation.

.. code-block:: lean

   example (P Q : Prop) : P → (P ∨ ¬ Q) := by
     intro hP
     left
     apply hP

Example
~~~~~~~

We can think of propositional logic statements in the following way. Imagine that each variable,
like :math:`P`, can be either "true" or "false".  There are fixed rules for how truth and
falsehood combine under logical operations.  For example, :math:`P \land Q` is true if :math:`P`
and :math:`Q` are both true, and otherwise it is false.  We can record this information in a table
called a *truth table*:

.. raw:: html

   <table cellpadding="5" style="border:1px solid gray; border-collapse: collapse">
   <thead>
   <tr>
     <th style="border:1px solid gray">P</th>
     <th style="border:1px solid gray">Q</th>
     <th style="border:1px solid gray">(P ∧ Q)</th></tr>
   </thead>
   <tbody>
   <tr>
     <td style="border:1px solid gray; background-color:limegreen">true</td>
     <td style="border:1px solid gray; background-color:limegreen">true</td>
     <td style="border:1px solid gray; background-color:limegreen">true</td></tr>
   <tr><td style="border:1px solid gray; background-color:lightcoral">false</td>
     <td style="border:1px solid gray; background-color:limegreen">true</td>
     <td style="border:1px solid gray; background-color:lightcoral">false</td></tr>
   <tr><td style="border:1px solid gray; background-color:limegreen">true</td>
     <td style="border:1px solid gray; background-color:lightcoral">false</td>
     <td style="border:1px solid gray; background-color:lightcoral">false</td></tr>
   <tr><td style="border:1px solid gray; background-color:lightcoral">false</td>
     <td style="border:1px solid gray; background-color:lightcoral">false</td>
     <td style="border:1px solid gray; background-color:lightcoral">false</td></tr>
   </tbody>
   </table>
   <br />

.. only:: latex

   .. image:: /_static/tt-and.png
      :width: 100%

Likewise here is the rule for :math:`\lnot P`: it is the opposite of :math:`P`.

.. raw:: html

   <table cellpadding="5"style="border:1px solid gray; border-collapse: collapse"><thead><tr><th style="border:1px solid gray">P</th><th style="border:1px solid gray">¬P</th></tr></thead><tbody><tr><td style="border:1px solid gray; background-color:limegreen">true</td><td style="border:1px solid gray; background-color:lightcoral">false</td></tr><tr><td style="border:1px solid gray; background-color:lightcoral">false</td><td style="border:1px solid gray; background-color:limegreen">true</td></tr></tbody></table>
   <br />

.. only:: latex

   .. image:: /_static/tt-not.png
      :width: 100%

Using the rules for the basic operations, we can work out the truth table for a more complex
statement step by step from the operations it's composed of.  For example, here's how to find
the truth table for :math:`\lnot(P \land \lnot Q)`: first compute the table for :math:`\lnot Q`, then
for :math:`P \land \lnot Q`, then finally for :math:`\lnot(P \land \lnot Q)`.

.. raw:: html

   <table cellpadding="5"style="border:1px solid gray; border-collapse: collapse"><thead><tr><th style="border:1px solid gray">P</th><th style="border:1px solid gray">Q</th><th style="border:1px solid gray">¬Q</th><th style="border:1px solid gray">(P ∧ ¬Q)</th><th style="border:1px solid gray">¬(P ∧ ¬Q)</th></tr></thead><tbody><tr><td style="border:1px solid gray; background-color:limegreen">true</td><td style="border:1px solid gray; background-color:limegreen">true</td><td style="border:1px solid gray; background-color:lightcoral">false</td><td style="border:1px solid gray; background-color:lightcoral">false</td><td style="border:1px solid gray; background-color:limegreen">true</td></tr><tr><td style="border:1px solid gray; background-color:lightcoral">false</td><td style="border:1px solid gray; background-color:limegreen">true</td><td style="border:1px solid gray; background-color:lightcoral">false</td><td style="border:1px solid gray; background-color:lightcoral">false</td><td style="border:1px solid gray; background-color:limegreen">true</td></tr><tr><td style="border:1px solid gray; background-color:limegreen">true</td><td style="border:1px solid gray; background-color:lightcoral">false</td><td style="border:1px solid gray; background-color:limegreen">true</td><td style="border:1px solid gray; background-color:limegreen">true</td><td style="border:1px solid gray; background-color:lightcoral">false</td></tr><tr><td style="border:1px solid gray; background-color:lightcoral">false</td><td style="border:1px solid gray; background-color:lightcoral">false</td><td style="border:1px solid gray; background-color:limegreen">true</td><td style="border:1px solid gray; background-color:lightcoral">false</td><td style="border:1px solid gray; background-color:limegreen">true</td></tr></tbody></table>
   <br />

.. only:: latex

   .. image:: /_static/tt-composite.png
      :width: 100%

You should practise doing this by hand, but the Lean command ``#truth_table`` will also do it
automatically.

.. code-block:: lean

   #truth_table ¬(P ∧ ¬ Q)

That's how I generated these pictures! The ``#truth_table`` command was written by Joseph Rotella
with contributions from Ryan Edmonds; both are students at Brown University.

Exercise
~~~~~~~~

Here are the rules for the remaining basic logical operations:

.. raw:: html

   <table cellpadding="5"style="border:1px solid gray; border-collapse: collapse"><thead><tr><th style="border:1px solid gray">P</th><th style="border:1px solid gray">Q</th><th style="border:1px solid gray">(P ∨ Q)</th></tr></thead><tbody><tr><td style="border:1px solid gray; background-color:limegreen">true</td><td style="border:1px solid gray; background-color:limegreen">true</td><td style="border:1px solid gray; background-color:limegreen">true</td></tr><tr><td style="border:1px solid gray; background-color:lightcoral">false</td><td style="border:1px solid gray; background-color:limegreen">true</td><td style="border:1px solid gray; background-color:limegreen">true</td></tr><tr><td style="border:1px solid gray; background-color:limegreen">true</td><td style="border:1px solid gray; background-color:lightcoral">false</td><td style="border:1px solid gray; background-color:limegreen">true</td></tr><tr><td style="border:1px solid gray; background-color:lightcoral">false</td><td style="border:1px solid gray; background-color:lightcoral">false</td><td style="border:1px solid gray; background-color:lightcoral">false</td></tr></tbody></table>
   <br /><table cellpadding="5"style="border:1px solid gray; border-collapse: collapse"><thead><tr><th style="border:1px solid gray">P</th><th style="border:1px solid gray">Q</th><th style="border:1px solid gray">(P → Q)</th></tr></thead><tbody><tr><td style="border:1px solid gray; background-color:limegreen">true</td><td style="border:1px solid gray; background-color:limegreen">true</td><td style="border:1px solid gray; background-color:limegreen">true</td></tr><tr><td style="border:1px solid gray; background-color:lightcoral">false</td><td style="border:1px solid gray; background-color:limegreen">true</td><td style="border:1px solid gray; background-color:limegreen">true</td></tr><tr><td style="border:1px solid gray; background-color:limegreen">true</td><td style="border:1px solid gray; background-color:lightcoral">false</td><td style="border:1px solid gray; background-color:lightcoral">false</td></tr><tr><td style="border:1px solid gray; background-color:lightcoral">false</td><td style="border:1px solid gray; background-color:lightcoral">false</td><td style="border:1px solid gray; background-color:limegreen">true</td></tr></tbody></table>
   <br /><table cellpadding="5"style="border:1px solid gray; border-collapse: collapse"><thead><tr><th style="border:1px solid gray">P</th><th style="border:1px solid gray">Q</th><th style="border:1px solid gray">(P ↔ Q)</th></tr></thead><tbody><tr><td style="border:1px solid gray; background-color:limegreen">true</td><td style="border:1px solid gray; background-color:limegreen">true</td><td style="border:1px solid gray; background-color:limegreen">true</td></tr><tr><td style="border:1px solid gray; background-color:lightcoral">false</td><td style="border:1px solid gray; background-color:limegreen">true</td><td style="border:1px solid gray; background-color:lightcoral">false</td></tr><tr><td style="border:1px solid gray; background-color:limegreen">true</td><td style="border:1px solid gray; background-color:lightcoral">false</td><td style="border:1px solid gray; background-color:lightcoral">false</td></tr><tr><td style="border:1px solid gray; background-color:lightcoral">false</td><td style="border:1px solid gray; background-color:lightcoral">false</td><td style="border:1px solid gray; background-color:limegreen">true</td></tr></tbody></table>
   <br />

.. only:: latex

   .. image:: /_static/tt-or.png
      :width: 100%

   .. image:: /_static/tt-imp.png
      :width: 100%

   .. image:: /_static/tt-iff.png
      :width: 100%

.. admonition:: Problem

   Work out the truth table for :math:`P \leftrightarrow (\lnot P \lor Q)`.

Then check it in Lean.

Example
~~~~~~~

Two propositional logic formulas are said to be *logically equivalent*, if the "if and only if"
between them can be proved in Lean.  For example,

.. admonition:: Problem

   Show that :math:`P \lor P` is logically equivalent to :math:`P`.

.. code-block:: lean

   example (P : Prop) : (P ∨ P) ↔ P := by
     constructor
     · intro h
       obtain h1 | h2 := h
       · apply h1
       · apply h2
     · intro h
       left
       apply h

An important caveat here is that there is still one logic tactic which hasn't been introduced yet
(see :numref:`Section %s <lem>`).  So there are some pairs of propositional logic
formulas which are logically equivalent in a way that we can't yet demonstrate.

Example
~~~~~~~

.. admonition:: Problem

   Show that :math:`P \land (Q \lor R)` is logically equivalent to
   :math:`(P \land Q) \lor (P \land R)`.

This is a long one. I've done the first direction and left the second for you.

.. code-block:: lean

   example (P Q R : Prop) : (P ∧ (Q ∨ R)) ↔ ((P ∧ Q) ∨ (P ∧ R)) := by
     constructor
     · intro h
       obtain ⟨h1, h2 | h2⟩ := h
       · left
         constructor
         · apply h1
         · apply h2
       · right
         constructor
         · apply h1
         · apply h2
     · sorry

We will not prove it in this book, but two statements in propositional logic are logically
equivalent if and only if they have the same truth table.  For example, compare the output of these
two Lean commands:

.. code-block:: lean

   #truth_table P ∧ (Q ∨ R)
   #truth_table (P ∧ Q) ∨ (P ∧ R)

.. _quantifier_logical_equivalence:

Example
~~~~~~~

We can also perform this kind of abstract logic game when quantifiers are involved.

.. code-block:: lean

   example {P Q : α → Prop} (h1 : ∀ x : α, P x) (h2 : ∀ x : α, Q x) :
       ∀ x : α, P x ∧ Q x := by
     intro x
     constructor
     · apply h1
     · apply h2

Here the :math:`P` and :math:`Q` are *predicates*, abstractions of a statement involving a variable
(here called :math:`x`).  Statements about quantified predicates are sometimes referred to as
*first-order logic*.

Here's another example of abstract logical reasoning involving quantifiers.

.. code-block:: lean

   example {P : α → β → Prop} (h : ∃ x : α, ∀ y : β, P x y) :
       ∀ y : β, ∃ x : α, P x y := by
     obtain ⟨x, hx⟩ := h
     intro y
     use x
     apply hx

The concept of logical equivalence also still makes sense in this setting.

.. admonition:: Problem

   Show that :math:`\lnot\exists x, P(x)` is logically equivalent to :math:`\forall x, \lnot P(x)`.

.. code-block:: lean

   example (P : α → Prop) : ¬ (∃ x, P x) ↔ ∀ x, ¬ P x := by
     constructor
     · intro h a ha
       have : ∃ x, P x
       · use a
         apply ha
       contradiction
     · intro h h'
       obtain ⟨x, hx⟩ := h'
       have : ¬ P x := h x
       contradiction

.. _logical_equivalence_exercises:

Exercises
~~~~~~~~~

1. Prove the following propositional logic statement:

   .. code-block:: lean

      example {P Q : Prop} (h : P ∧ Q) : P ∨ Q := by
        sorry

2. Prove the following propositional logic statement:

   .. code-block:: lean

      example {P Q R : Prop} (h1 : P → Q) (h2 : P → R) (h3 : P) : Q ∧ R := by
        sorry

3. Prove the following propositional logic statement:

   .. code-block:: lean

      example (P : Prop) : ¬(P ∧ ¬ P) := by
        sorry

4. Prove the following propositional logic statement:

   .. code-block:: lean

      example {P Q : Prop} (h1 : P ↔ ¬ Q) (h2 : Q) : ¬ P := by
        sorry

5. Prove the following propositional logic statement:

   .. code-block:: lean

      example {P Q : Prop} (h1 : P ∨ Q) (h2 : Q → P) : P := by
        sorry

6. Prove the following propositional logic statement:

   .. code-block:: lean

      example {P Q R : Prop} (h : P ↔ Q) : (P ∧ R) ↔ (Q ∧ R) := by
        sorry

7. Prove that :math:`P \land P` is logically equivalent to :math:`P`.

   .. code-block:: lean

      example (P : Prop) : (P ∧ P) ↔ P := by
        sorry

8. Prove that :math:`P \lor Q` is logically equivalent to :math:`Q \lor P`.

   .. code-block:: lean

      example (P Q : Prop) : (P ∨ Q) ↔ (Q ∨ P) := by
        sorry

9. Prove that :math:`\lnot(P \lor Q)` is logically equivalent to :math:`\lnot P \land \lnot Q`.

   This theorem is in the library under the name ``not_or``. It is one of `"De Morgan's laws" <https://en.wikipedia.org/wiki/De_Morgan%27s_laws>`_.

   .. code-block:: lean

      example (P Q : Prop) : ¬(P ∨ Q) ↔ (¬P ∧ ¬Q) := by
        sorry

10. Prove the following first-order logic statement:

    .. code-block:: lean

       example {P Q : α → Prop} (h1 : ∀ x, P x → Q x) (h2 : ∀ x, P x) : ∀ x, Q x := by
         sorry

11. Prove the following first-order logic statement:

    .. code-block:: lean

       example {P Q : α → Prop} (h : ∀ x, P x ↔ Q x) : (∃ x, P x) ↔ (∃ x, Q x) := by
         sorry

12. Show that :math:`\exists x \ y, P(x, y)` is logically equivalent to
    :math:`\exists y \ x, P(x, y)`.

    .. code-block:: lean

       example (P : α → β → Prop) : (∃ x y, P x y) ↔ ∃ y x, P x y := by
         sorry

13. Show that :math:`\forall x \ y, P(x, y)` is logically equivalent to
    :math:`\forall y \ x, P(x, y)`.

    .. code-block:: lean

       example (P : α → β → Prop) : (∀ x y, P x y) ↔ ∀ y x, P x y := by
         sorry

14. Show that :math:`(\exists x, P(x)) \land Q` is logically equivalent to
    :math:`\exists x, (P(x) \land Q)`.

    .. code-block:: lean

       example (P : α → Prop) (Q : Prop) : ((∃ x, P x) ∧ Q) ↔ ∃ x, (P x ∧ Q) := by
         sorry
