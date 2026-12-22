language "glsl" """
vec4 shade(vec2 uv) {
	// unbalanced brace } in comment
	return vec4(uv, 0.0, 1.0);
}
"""

int main(void) {
	return 0;
}
