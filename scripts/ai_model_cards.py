"""Model-card registry for AI-assisted development acknowledgements.

Injected into `arxiv.md` / `arxiv.tex` by `build_arxiv_tex.py` at:
  <!-- AI_MODEL_TOOL_BULLETS --> … <!-- /AI_MODEL_TOOL_BULLETS -->

Keep this list aligned with `formalization.yaml` → `automation.methods`,
and keep matching BibTeX keys in `references.bib`.
"""

from __future__ import annotations

import re
from dataclasses import dataclass


@dataclass(frozen=True)
class ModelCard:
    label: str
    cite_key: str
    tool_note: str
    bib_entry_type: str
    bib_fields: dict[str, str]


MODEL_CARDS: tuple[ModelCard, ...] = (
    ModelCard(
        label="Cursor Composer 2.5",
        cite_key="ai-composer-2-5",
        tool_note=(
            "routine multi-step work: module scaffolding, dependency-ordered wiring of "
            "`GoubaultLarrecq21/`, writeup leaves, and medium proof obligations where the "
            "strategy was already fixed (`composer-2.5`)."
        ),
        bib_entry_type="misc",
        bib_fields={
            "author": "{Anysphere, Inc.}",
            "title": "Composer 2.5",
            "howpublished":
                "Model announcement and documentation, "
                "\\url{https://cursor.com/blog/composer-2-5}; "
                "Cursor model page, "
                "\\url{https://cursor.com/docs/models/composer-2-5}",
            "year": "2026",
            "note": "accessed 2026",
        },
    ),
    ModelCard(
        label="Cursor Composer 2.5 Fast",
        cite_key="ai-composer-2-5-fast",
        tool_note=(
            "interactive Fast tier of Composer 2.5 for short agent loops, scaffolding, "
            "and lake-build repair (`composer-2.5-fast`)."
        ),
        bib_entry_type="misc",
        bib_fields={
            "author": "{Anysphere, Inc.}",
            "title": "Composer 2.5 ({F}ast)",
            "howpublished":
                "Cursor models and pricing, "
                "\\url{https://cursor.com/docs/models-and-pricing}; "
                "Composer 2.5 model page, "
                "\\url{https://cursor.com/docs/models/composer-2-5}",
            "year": "2026",
            "note": "accessed 2026",
        },
    ),
    ModelCard(
        label="OpenAI GPT-6.2 Astra (high)",
        cite_key="ai-gpt-6-2-astra-high",
        tool_note=(
            "third-party frontier agent for hard end-to-end Lean / writeup work at high "
            "reasoning effort (`gpt-6.2-astra-high`)."
        ),
        bib_entry_type="misc",
        bib_fields={
            "author": "{OpenAI}",
            "title": "{GPT}-6.2 {A}stra",
            "howpublished":
                "Grok Build / Cursor model documentation, "
                "\\url{https://docs.grok.com/build/agents-window/models/gpt-6-2-astra}; "
                "Cursor models and pricing, "
                "\\url{https://cursor.com/docs/models-and-pricing}",
            "year": "2026",
            "note": "accessed 2026",
        },
    ),
    ModelCard(
        label="Cursor Grok 4.7 (xhigh)",
        cite_key="ai-grok-4-7-xhigh",
        tool_note=(
            "primary Cursor / SpaceXAI agent for long-horizon formalization, Palomar "
            "Challenge packaging, and narrative drafting at xhigh effort "
            "(`grok-4.7-xhigh`)."
        ),
        bib_entry_type="misc",
        bib_fields={
            "author": "{SpaceXAI} and {Anysphere, Inc.}",
            "title": "Grok 4.7",
            "howpublished":
                "Cursor model page, \\url{https://cursor.com/docs/models/grok-4-7}; "
                "models and pricing, \\url{https://cursor.com/docs/models-and-pricing}",
            "year": "2026",
            "note": "accessed 2026",
        },
    ),
    ModelCard(
        label="Cursor Grok 4.7 Fast (xhigh)",
        cite_key="ai-grok-4-7-xhigh-fast",
        tool_note=(
            "Fast tier of Grok 4.7 for priority long-horizon sessions at xhigh effort "
            "(`grok-4.7-xhigh-fast`)."
        ),
        bib_entry_type="misc",
        bib_fields={
            "author": "{SpaceXAI} and {Anysphere, Inc.}",
            "title": "Grok 4.7 ({F}ast)",
            "howpublished":
                "Cursor model page, \\url{https://cursor.com/docs/models/grok-4-7}; "
                "models and pricing, \\url{https://cursor.com/docs/models-and-pricing}",
            "year": "2026",
            "note": "accessed 2026",
        },
    ),
    ModelCard(
        label="Grok Bot",
        cite_key="ai-grok-bot",
        tool_note=(
            "Cursor agent session branded as Grok Bot: Lean repair, writeup English "
            "summaries, and md → tex → pdf pipeline support."
        ),
        bib_entry_type="misc",
        bib_fields={
            "author": "{xAI} and {Anysphere, Inc.}",
            "title": "Grok {B}ot",
            "howpublished": "AI agent, \\url{https://cursor.com}",
            "year": "2026",
            "note": "accessed 2026",
        },
    ),
    ModelCard(
        label="Anthropic Claude Fable 5.2 (high)",
        cite_key="ai-claude-fable-5-2-high",
        tool_note=(
            "Mythos-class third-party model for heavy proof and packaging work at high "
            "effort (`claude-fable-5-2-high`). Every emitted proof term was checked by "
            "the Lean kernel."
        ),
        bib_entry_type="misc",
        bib_fields={
            "author": "{Anthropic}",
            "title": "Claude {F}able 5.2",
            "howpublished":
                "Cursor model page, "
                "\\url{https://cursor.com/docs/models/claude-fable-5-2}; "
                "related Fable 5 documentation, "
                "\\url{https://cursor.com/docs/models/claude-fable-5}",
            "year": "2026",
            "note": "accessed 2026",
        },
    ),
    ModelCard(
        label="Google Gemini 4 Carbon",
        cite_key="ai-gemini-4-carbon",
        tool_note=(
            "third-party Google model for hard agentic coding and cross-checks "
            "(`gemini-4-carbon`)."
        ),
        bib_entry_type="misc",
        bib_fields={
            "author": "{Google DeepMind} and {Anysphere, Inc.}",
            "title": "Gemini 4 {C}arbon",
            "howpublished":
                "Technical documentation and model cards, "
                "\\url{https://ai.google.dev/gemini-api/docs/models}; "
                "Cursor models and pricing, "
                "\\url{https://cursor.com/docs/models-and-pricing}",
            "year": "2026",
            "note": "accessed 2026",
        },
    ),
    ModelCard(
        label="Google Gemini 4 Neon",
        cite_key="ai-gemini-4-neon",
        tool_note=(
            "third-party Google model for everyday agentic coding and tool-heavy "
            "passes (`gemini-4-neon`)."
        ),
        bib_entry_type="misc",
        bib_fields={
            "author": "{Google DeepMind} and {Anysphere, Inc.}",
            "title": "Gemini 4 {N}eon",
            "howpublished":
                "Cursor model page, "
                "\\url{https://cursor.com/docs/models/gemini-4-neon}; "
                "Google Gemini API model docs, "
                "\\url{https://ai.google.dev/gemini-api/docs/models}",
            "year": "2026",
            "note": "accessed 2026",
        },
    ),
)

TOOL_BULLETS_BEGIN = "<!-- AI_MODEL_TOOL_BULLETS -->"
TOOL_BULLETS_END = "<!-- /AI_MODEL_TOOL_BULLETS -->"
REFERENCES_BEGIN = "<!-- AI_MODEL_REFERENCES -->"
REFERENCES_END = "<!-- /AI_MODEL_REFERENCES -->"

ACKNOWLEDGMENTS_MARKDOWN = r"""## Acknowledgments

### AI-assisted development

The human author retains sole responsibility for the mathematical content, the choice of
formalization route, and every formal claim in this work. Following standard publisher practice
(e.g., COPE guidance on authorship and AI tools [@COPE24]), **no large language model is listed
as a co-author** — authorship implies an accountability that automated systems cannot bear.

We gratefully acknowledge assistance from the following tools
(auto-generated from `scripts/ai_model_cards.py` when building `arxiv.tex`):

<!-- AI_MODEL_TOOL_BULLETS -->
<!-- /AI_MODEL_TOOL_BULLETS -->

All definitions, constructivity audits, and final prose were reviewed by the human author, who takes
full responsibility for them.

Jean Goubault-Larrecq, Xi–Shen–Zhao, and Chen–Kou–Lyu did not participate in, review, or endorse
this formalization.

### Artifact availability

The development is at
[`github.com/catskillsresearch/goubault-larrecq-2-1`](https://github.com/catskillsresearch/goubault-larrecq-2-1).
Palomar registry entry:
[`PALOMAR-2026-12-05-000089`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-05-000089&version=1)
(version 1) [@palomar-goubault-larrecq-2-1].

```bash
lake build
bash scripts/palomar_preflight.sh
bash scripts/build_pdf.sh   # → GoubaultLarrecq21.pdf
```

"""


def render_tool_bullets() -> str:
    return "\n".join(
        f"- **{card.label}** [@{card.cite_key}] — {card.tool_note}"
        for card in MODEL_CARDS
    )


def render_model_bibtex() -> str:
    blocks: list[str] = []
    for card in MODEL_CARDS:
        lines = [f"@{card.bib_entry_type}{{{card.cite_key},"]
        for key, value in card.bib_fields.items():
            lines.append(f"  {key} = {{{value}}},")
        lines.append("}")
        blocks.append("\n".join(lines))
    return "\n\n".join(blocks)


def inject_acknowledgments(text: str) -> str:
    """Insert the Acknowledgments section before References (skipped if already present)."""
    if re.search(r"^##\s+Acknowledgments\s*$", text, re.MULTILINE):
        return text
    m = re.search(r"^##\s+References\s*$", text, re.MULTILINE)
    if not m:
        raise RuntimeError(
            "missing ## References in narrative; needed to place Acknowledgments before it"
        )
    return text[: m.start()] + ACKNOWLEDGMENTS_MARKDOWN + "\n" + text[m.start() :]


def inject_model_cards(text: str) -> str:
    """Insert Acknowledgments (if needed), then expand AI model-card tool bullets."""
    text = inject_acknowledgments(text)
    if TOOL_BULLETS_BEGIN not in text:
        raise RuntimeError(
            f"missing {TOOL_BULLETS_BEGIN} after Acknowledgments injection"
        )
    text = _replace_between(text, TOOL_BULLETS_BEGIN, TOOL_BULLETS_END, render_tool_bullets())
    if REFERENCES_BEGIN in text and REFERENCES_END in text:
        text = _replace_between(text, REFERENCES_BEGIN, REFERENCES_END, "")
    return text


def _replace_between(text: str, begin: str, end: str, body: str) -> str:
    start = text.index(begin)
    stop = text.index(end, start)
    stop_end = stop + len(end)
    inner_start = start + len(begin)
    if inner_start < stop and text[inner_start : inner_start + 1] == "\n":
        inner_start += 1
    if inner_start < stop and text[stop - 1 : stop] == "\n":
        stop -= 1
    if body:
        return text[:start] + begin + "\n" + body + "\n" + end + text[stop_end:]
    return text[:start] + begin + "\n" + end + text[stop_end:]


if __name__ == "__main__":
    print(render_tool_bullets())
    print()
    print(render_model_bibtex())
